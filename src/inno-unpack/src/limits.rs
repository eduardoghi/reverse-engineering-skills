//! What the limits of the system leave for this process. Rust ends the program at once when the system refuses memory, and
//! a cgroup over its limit is killed, both with the temporary directory still there, so extract asks for less beforehand.
//! Only Linux tells its limits this way.

use std::fs;
use std::path::Path;

/// Address space that a thread can take. glibc reserves 64 MiB for what each one allocates, and twice that while it does.
/// Less of it counts as data, and the same figure then leaves room to spare.
const PER_THREAD_ADDRESSES: u64 = 1 << 27;
/// Memory of a cgroup for each thread. One can keep the largest dictionary that it had, and dictionaries share 256 MiB.
const PER_THREAD_MEMORY: u64 = 1 << 28;

/// How many of the threads asked for fit under `ulimit -v` and `ulimit -d`, beside the dictionaries that share `shared`
/// bytes, and under the memory limit of the cgroup. With none, the program does the work on its own thread, which takes
/// none of this.
pub fn threads(asked: usize, shared: u64) -> usize {
    if !cfg!(target_os = "linux") {
        return asked;
    }
    let cgroups = Path::new("/sys/fs/cgroup");
    threads_under(asked, shared, Path::new("/proc/self"), cgroups)
}

fn threads_under(asked: usize, shared: u64, process: &Path, cgroups: &Path) -> usize {
    let fitting = |left: u64, each| usize::try_from(left / each).unwrap_or(usize::MAX);
    let mut threads = asked;
    if let Some(left) = under_ulimits(process) {
        let left = left.saturating_sub(shared);
        threads = threads.min(fitting(left, PER_THREAD_ADDRESSES));
    }
    if let Some(limit) = cgroup_memory(process, cgroups) {
        threads = threads.min(fitting(limit, PER_THREAD_MEMORY));
    }
    threads
}

/// Bytes that are left under the limits on the address space and on the data, when there is one.
fn under_ulimits(process: &Path) -> Option<u64> {
    let number = |file, name| {
        let text = fs::read_to_string(process.join(file)).ok()?;
        let line = text.lines().find_map(|line| line.strip_prefix(name))?;
        // There is no number when there is no limit.
        line.split_whitespace().next()?.parse::<u64>().ok()
    };
    // Each limit with what counts against it.
    let limits = [
        ("Max address space", "VmSize:"),
        ("Max data size", "VmData:"),
    ];
    let left = limits.into_iter().filter_map(|(limit, used)| {
        let limit = number("limits", limit)?;
        let used = number("status", used)?;
        Some(limit.saturating_sub(used.saturating_mul(1024)))
    });
    left.min()
}

/// The lowest memory limit of the cgroup of the process and of the ones above it, in the second version of cgroups.
fn cgroup_memory(process: &Path, cgroups: &Path) -> Option<u64> {
    let text = fs::read_to_string(process.join("cgroup")).ok()?;
    let group = text.lines().find_map(|line| line.strip_prefix("0::/"))?;
    let limits = Path::new(group).ancestors().filter_map(|group| {
        let limit = fs::read_to_string(cgroups.join(group).join("memory.max")).ok()?;
        // It says max when there is no limit.
        limit.trim().parse::<u64>().ok()
    });
    limits.min()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn threads_fit_in_the_limits() {
        let name = format!("inno-unpack-threads-{}", std::process::id());
        let root = std::env::temp_dir().join(name);
        let [process, cgroups] = ["process", "cgroups"].map(|folder| root.join(folder));
        fs::create_dir_all(cgroups.join("a/b")).unwrap();
        fs::create_dir_all(&process).unwrap();
        let fits = |asked| threads_under(asked, 1 << 28, &process, &cgroups);
        // Nothing to read.
        assert_eq!(fits(64), 64);
        let status = "Name:\tx\nVmSize:\t    1024 kB\nVmData:\t     512 kB\n";
        fs::write(process.join("status"), status).unwrap();
        for (limit, expected) in [
            ("unlimited", 64),
            ("1048576", 0),
            // 1 MiB is in use and 256 MiB are of the dictionaries, so 6 threads and a part are left.
            ("1100000000", 6),
            // Six would fit without what is in use.
            ("1073741824", 5),
        ] {
            let line = format!("Max address space         {limit}           unlimited\n");
            fs::write(process.join("limits"), line).unwrap();
            assert_eq!(fits(64), expected, "{limit}");
        }
        // The one that leaves less counts.
        for (space, data, expected) in [
            ("unlimited", "1100000000", 6),
            ("1100000000", "unlimited", 6),
            ("1100000000", "600000000", 2),
        ] {
            let lines = format!(
                "Max data size             {data}           unlimited\n\
                 Max address space         {space}           unlimited\n"
            );
            fs::write(process.join("limits"), lines).unwrap();
            assert_eq!(fits(64), expected, "{space} {data}");
        }
        fs::remove_file(process.join("limits")).unwrap();
        fs::write(process.join("cgroup"), "1:name=x:/c\n0::/a/b\n").unwrap();
        fs::write(cgroups.join("a/b/memory.max"), "max\n").unwrap();
        assert_eq!(fits(64), 64);
        for (file, limit, expected) in [
            ("a/b/memory.max", "1073741824\n", 4),
            // The one above counts as much.
            ("a/memory.max", "209715200\n", 0),
            ("memory.max", "max\n", 0),
        ] {
            fs::write(cgroups.join(file), limit).unwrap();
            assert_eq!(fits(64), expected, "{file}");
        }
        fs::remove_dir_all(&root).unwrap();
    }
}
