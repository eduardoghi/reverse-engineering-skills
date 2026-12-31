//! Every command with each quota of the run cut short. Whatever the cut, the
//! answer is whole and the status is 0, or the status is 2 and standard error
//! says why. No cut gives the status 1, which says that nothing was found.

use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use bpl_xref::Limits;

use super::class_images::{Class, Package};
use super::probe_image::{FORM, probe, with_forms};
use super::run;

/// What [`super::outside`] is in the tests of this binary.
pub mod outside {
    use std::cell::{Cell, RefCell};
    use std::io::{self, Write};

    use bpl_xref::Limits;

    thread_local! {
        pub static WRITTEN: RefCell<[Vec<u8>; 2]> = const { RefCell::new([Vec::new(), Vec::new()]) };
        pub static CUT: Cell<fn(&mut Limits, u64)> = const { Cell::new(|_, _| ()) };
        pub static LEFT: Cell<u64> = const { Cell::new(0) };
    }

    pub struct Stdout(usize);

    impl Write for Stdout {
        fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
            WRITTEN.with_borrow_mut(|streams| streams[self.0].write(bytes))
        }

        fn flush(&mut self) -> io::Result<()> {
            Ok(())
        }
    }

    pub fn stdout() -> io::Result<Stdout> {
        Ok(Stdout(0))
    }

    pub fn stderr() -> io::Result<Stdout> {
        Ok(Stdout(1))
    }

    pub fn limits(mut limits: Limits) -> Limits {
        CUT.get()(&mut limits, LEFT.get());
        limits
    }
}

/// The limits that a test cuts, with the words of the error of each.
type Quota = (&'static str, fn(&mut Limits, u64));

const QUOTAS: [Quota; 2] = [
    ("work limit exceeded", |limits, left| {
        limits.work = limits.work.min(left);
    }),
    ("memory limit exceeded", |limits, left| {
        limits.memory_bytes = limits.memory_bytes.min(left);
    }),
];

/// The probe in a file, removed at the end of the test.
struct File(PathBuf);

impl File {
    fn new(name: &str) -> Self {
        Self::of(name, &with_forms(probe().package, &[Some(FORM)]))
    }

    fn of(name: &str, bytes: &[u8]) -> Self {
        let name = format!("bpl-quotas-{}-{name}.exe", std::process::id());
        let path = std::env::temp_dir().join(name);
        std::fs::write(&path, bytes).unwrap();
        Self(path)
    }
}

impl Drop for File {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.0);
    }
}

/// The status, stdout and stderr of a run with `left` of the quota.
fn told(args: &[OsString], quota: Quota, left: u64) -> (ExitCode, String, String) {
    outside::CUT.set(quota.1);
    outside::LEFT.set(left);
    let status = run(args.iter().cloned());
    let [out, err] = outside::WRITTEN
        .take()
        .map(|text| String::from_utf8(text).unwrap());
    (status, out, err)
}

/// Runs `args` with cuts of each quota from nothing to what the whole answer
/// needs, closer together at the end, where the flows are followed, and
/// returns the stderr of each cut answer.
fn check(args: &[OsString]) -> Vec<String> {
    let mut cuts = Vec::new();
    for quota in QUOTAS {
        let whole = told(args, quota, u64::MAX);
        assert_eq!(whole.0, ExitCode::SUCCESS, "{args:?} {}", whole.2);
        let (mut short, mut enough) = (0, 1);
        while told(args, quota, enough) != whole {
            (short, enough) = (enough, 2 * enough);
        }
        while enough - short > 1 {
            let middle = short + (enough - short) / 2;
            match told(args, quota, middle) == whole {
                true => enough = middle,
                false => short = middle,
            }
        }
        let mut ended = 0;
        let cuts_from = |from: u64| (from..enough).step_by(((enough - from) / 200).max(1) as usize);
        for left in cuts_from(0).chain(cuts_from(enough - enough / 32)) {
            let cut = told(args, quota, left);
            if cut == whole {
                continue;
            }
            let (status, _, stderr) = &cut;
            assert_eq!(*status, ExitCode::from(2), "{args:?} {left}: {stderr}");
            assert!(!stderr.is_empty(), "{args:?} {left}");
            let last = stderr.lines().last().unwrap();
            ended += u32::from(last.ends_with(quota.0));
            cuts.push(stderr.clone());
        }
        assert!(ended > 0, "{args:?} never ends with {}", quota.0);
    }
    cuts
}

fn arguments(file: &Path, args: &[&str]) -> Vec<OsString> {
    let of = |&arg: &&str| match arg {
        "{file}" => file.into(),
        arg => arg.into(),
    };
    args.iter().map(of).collect()
}

/// The texts are the ways in which a quota can leave out a part of an answer
/// of the probe without ending the command.
#[test]
fn a_quota_cuts_any_command_with_2_and_a_reason() {
    let (file, probe) = (File::new("commands"), probe());
    for args in probe.commands() {
        let told = check(&arguments(&file.0, &args));
        let parts: &[&str] = match args[0] {
            "case" => &["sites not analyzed", "sites not checked"],
            "vcall" if args[2] == probe.received => &[
                "without an answer",
                "answered without all that could narrow them",
            ],
            "vcall" => &["without an answer"],
            "fingerprint" => &["functions without a digest"],
            "calls" | "str" => &["budget"],
            _ => &[],
        };
        for part in parts {
            assert!(
                told.iter().any(|text| text.contains(part)),
                "{args:?} {part}"
            );
        }
    }
}

#[test]
fn a_quota_that_ends_in_a_second_file_names_it() {
    let (file, with) = (File::new("first"), File::new("second"));
    let probe = probe();
    let mut args = arguments(&file.0, &["vcall", "{file}", &probe.call, "--with"]);
    args.push(with.0.clone().into());
    let about = format!("bpl-xref: {}: ", with.0.display());
    assert!(check(&args).iter().any(|text| text.starts_with(&about)));
}

/// What tells the interface of a call comes after every other answer. A quota
/// that ends there leaves an answer, the status 2 and the reason. It is read whatever is refused.
#[test]
fn a_quota_that_ends_in_the_interfaces_is_told() {
    let mut package = Package::new("app.bpl");
    package.interface_type("IShape", 0, [7; 16]);
    package.put(b"\x03App");
    // mov edx, [eax]; call [edx + 4]; ret
    let start = package.put(&[0x8b, 0x10, 0xff, 0x52, 4, 0xc3]);
    let name = "@App@Draw$qqr38System@%DelphiInterface$t10App@IShape%";
    package.export(name, start);
    package.class(Class {
        name: b"TObject",
        ..Class::default()
    });
    let file = File::of("interfaces", &package.build());
    let site = format!("{:x}", start + 2);
    let told = |more: &[&str]| {
        let args = [&["vcall", "{file}", &site], more].concat();
        let cuts = check(&arguments(&file.0, &args));
        let line = "1 of 1 sites answered without all that could narrow them";
        cuts.iter().filter(|text| text.contains(line)).count()
    };
    for more in [&[][..], &["--without", "declared-types"]] {
        assert!(told(more) > 0, "{more:?}");
    }
}
