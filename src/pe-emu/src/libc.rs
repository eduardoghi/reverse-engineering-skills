//! The functions that programs import from the C library and from Windows, answered on the host, reading and writing
//! the memory of the guest.
//!
//! The behavior of the C library is that of the Microsoft CRT in the "C" locale. The DLL of an import says whether a
//! function is answered at all, so that one of the same name in another DLL isn't taken for it, and which runtime it
//! is, because `msvcrt.dll`, the `msvcr` runtimes before 14 and the universal CRT differ in `printf` and in a few
//! conversions. The ones of `kernel32.dll` are in `win32.rs`.
//! Everything that comes from the guest is bounded, so a wild size ends in a [`Stop`] and not in a host allocation.

mod classes;
mod convert;
mod exact;
mod float;
pub(crate) mod heap;
mod math;
pub(crate) mod memory;
mod powers;
mod printf;
mod secure;
mod sort;
mod string;
#[cfg(test)]
mod tests;
mod token;

/// The options that Visual C++ gives to `printf`, for a program that doesn't have its own.
pub(crate) const PRINT_OPTIONS: u64 = 0x24;

/// Why a built-in function could not finish. The emulator adds the name and the caller.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Stop {
    BadPointer(u64),
    Refused(String),
}

/// What a built-in function sees of the program that called it.
pub trait Guest {
    fn pointer_size(&self) -> usize;
    fn read(&mut self, at: u64, into: &mut [u8]) -> Result<(), Stop>;
    fn write(&mut self, at: u64, from: &[u8]) -> Result<(), Stop>;
    /// A zeroed block of the harness heap, or 0 when no program gets one of that size. The 16 bytes in front of it are
    /// for its header.
    fn alloc(&mut self, size: u64) -> Result<u64, Stop>;
    /// Whether the program can write to the first of some bytes, or `None` when they are not all mapped. It stops when
    /// they are, and their contents can't be known.
    fn can_write(&self, at: u64, size: u64) -> Result<Option<bool>, Stop>;
    /// Lets the program write to the pages that hold some bytes.
    fn unlock(&mut self, at: u64, size: u64) -> Result<(), Stop>;
    /// Argument by position, one pointer sized slot each.
    fn int(&mut self, index: usize) -> Result<u64, Stop>;
    /// Argument by position when every argument is a float of this size.
    fn f32(&mut self, index: usize) -> Result<f32, Stop>;
    fn f64(&mut self, index: usize) -> Result<f64, Stop>;
    /// Address of the arguments from this one on, in memory, for a variable number of them.
    fn rest(&mut self, index: usize) -> Result<u64, Stop>;
    /// Address of 0x100 bytes of the harness, in memory that a snapshot covers. The first dword is the seed of
    /// `rand`, and the second one is `errno`.
    fn seed(&self) -> u64;
    /// Address of the thread environment block of the program.
    fn thread_block(&self) -> u64;
    /// Stops when nobody knows which thread slots the program has in use.
    fn knows_thread_slots(&self) -> Result<(), Stop>;
    /// The options that the program gives to the `printf` of the universal CRT.
    fn print_options(&mut self) -> Result<u64, Stop>;
    /// How the program rounds, as `fegetround` sees it and in the two bits of a processor, so 0 is to the nearest,
    /// 1 is down, 2 is up and 3 is toward zero.
    fn rounding(&self) -> u8;
    /// Runs a function of the program with pointer sized arguments, cdecl on x86, for a callback such as the one of
    /// `qsort`.
    fn call(&mut self, function: u64, args: &[u64]) -> Result<u64, Stop>;
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub enum Value {
    Int(u64),
    F32(f32),
    F64(f64),
}

/// The kind of value a function returns.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Returns {
    Int,
    F32,
    F64,
}

/// The runtime an import comes from.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Crt {
    /// `msvcrt.dll`, the runtime that ships with Windows.
    Msvcrt,
    /// `msvcr40.dll` to `msvcr100.dll`, the runtimes of Visual Studio up to 2010.
    Msvcr,
    /// `msvcr110.dll`, which has a remainder by an infinity.
    Msvcr110,
    /// `msvcr120.dll`, which classes a few characters in another way.
    Msvcr120,
    /// The universal CRT, of Visual Studio 2015 and later.
    Universal,
}

/// The functions that a DLL has, by its name.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Source {
    Library(Crt),
    Windows,
}

/// The number in what follows the family in a name such as `msvcr120d` or `vcruntime140_1`, where `rest` is `120d`
/// or `140_1`. `None` when it goes on in a way that Microsoft doesn't name its DLLs.
fn version(rest: &str) -> Option<Option<u32>> {
    let end = rest
        .find(|c: char| !c.is_ascii_digit())
        .unwrap_or(rest.len());
    let (digits, tail) = rest.split_at_checked(end)?;
    let tail = tail.strip_prefix('d').unwrap_or(tail);
    let known = match tail.strip_prefix('_') {
        None => tail.is_empty(),
        Some(ending) => {
            let ending = ending.strip_suffix('d').unwrap_or(ending);
            let number = ending.strip_prefix("clr").unwrap_or(ending);
            matches!(ending, "app" | "threads")
                || !number.is_empty() && number.bytes().all(|byte| byte.is_ascii_digit())
        }
    };
    known.then(|| digits.parse().ok())
}

/// What the DLL of an import, in lowercase, is to the harness. `None` for one that it doesn't know.
fn source(dll: &str) -> Option<Source> {
    let name = dll.strip_suffix(".dll").unwrap_or(dll);
    let family = |start: &str| name.strip_prefix(start).and_then(version);
    let library = |crt| Some(Source::Library(crt));
    if matches!(name, "kernel32" | "kernelbase") || name.starts_with("api-ms-win-core-") {
        Some(Source::Windows)
    } else if name.starts_with("api-ms-win-crt-") {
        library(Crt::Universal)
    } else if name == "crtdll" || family("msvcrt").is_some() {
        library(Crt::Msvcrt)
    } else if let Some(Some(version)) = family("msvcr") {
        library(match version {
            110 => Crt::Msvcr110,
            120 => Crt::Msvcr120,
            ..140 => Crt::Msvcr,
            _ => Crt::Universal,
        })
    } else if family("ucrtbase").is_some() || matches!(family("vcruntime"), Some(Some(_))) {
        library(Crt::Universal)
    } else {
        None
    }
}

pub(crate) type Function = fn(&mut dyn Guest, Crt) -> Result<Value, Stop>;

/// A function of the C library, as the runtime of one DLL has it, or one of Windows.
#[derive(Debug, Clone, Copy)]
pub struct Builtin {
    function: Function,
    returns: Returns,
    crt: Crt,
    pops: u16,
}

impl Builtin {
    pub fn returns(self) -> Returns {
        self.returns
    }

    /// Bytes of arguments that the function takes off the stack on x86, 0 for a `cdecl` one.
    pub fn pops(self) -> u16 {
        self.pops
    }

    pub fn run(self, guest: &mut dyn Guest) -> Result<Value, Stop> {
        (self.function)(&mut exact::Exact(guest), self.crt)
    }
}

/// Where `errno` is, after the seed of `rand`.
fn errno_at(guest: &dyn Guest) -> Result<u64, Stop> {
    memory::offset(guest.seed(), 4)
}

fn set_errno(guest: &mut dyn Guest, code: u32) -> Result<(), Stop> {
    let at = errno_at(guest)?;
    guest.write(at, &code.to_le_bytes())
}

/// An `int` result, sign extended to the width of a register.
fn int(value: i32) -> Value {
    Value::Int(i64::from(value) as u64)
}

fn integer(function: Function) -> (Returns, Function) {
    (Returns::Int, function)
}

fn single(function: Function) -> (Returns, Function) {
    (Returns::F32, function)
}

fn double(function: Function) -> (Returns, Function) {
    (Returns::F64, function)
}

/// The C library that a program has in itself.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Runtime {
    crt: Crt,
    /// Whether it is of a Visual Studio before 2015, where `vsnprintf` is `_vsnprintf` and not the one of C99.
    older: bool,
}

impl Runtime {
    /// The one that the program also imports, by the DLLs in lowercase, or that of the major version of its linker.
    /// Microsoft links with the version of its Visual Studio, and 14 is the first one of the universal CRT. Other
    /// linkers put their own numbers there, all low, and what they link mostly calls `msvcrt.dll`.
    pub(crate) fn new<'a>(linker: u8, mut dlls: impl Iterator<Item = &'a str>) -> Self {
        let imported = dlls.find_map(|dll| match source(dll)? {
            Source::Library(crt) => Some(crt),
            Source::Windows => None,
        });
        let crt = imported.unwrap_or(match linker {
            14.. => Crt::Universal,
            12 => Crt::Msvcr120,
            11 => Crt::Msvcr110,
            7..=10 => Crt::Msvcr,
            _ => Crt::Msvcrt,
        });
        Self {
            crt,
            older: (4..14).contains(&linker),
        }
    }
}

/// The function an import asks for, by DLL in lowercase and name. Leading underscores of the names of the C library are
/// ignored.
pub fn find(dll: &str, name: &str) -> Option<Builtin> {
    match source(dll)? {
        Source::Library(crt) => library(crt, name),
        Source::Windows => windows(name),
    }
}

/// The function asked for by hand, as `name` for one that the program has in itself, or as `dll!name` for the one of
/// that DLL.
pub(crate) fn named(name: &str, inside: Runtime) -> Option<Builtin> {
    if let Some((dll, name)) = name.split_once('!') {
        return find(&dll.to_ascii_lowercase(), name);
    }
    if name == "vsnprintf" && !inside.older {
        return Some(c_library(inside.crt, integer(printf::standard::<true>)));
    }
    library(inside.crt, name).or_else(|| windows(name))
}

/// Bytes of arguments that an import takes off the stack on x86, when that is known. The callers of the C library do it
/// themselves.
pub(crate) fn pops(dll: &str, name: &str) -> Option<u16> {
    match source(dll)? {
        // A name with `?` is a method of a C++ class
        Source::Library(_) if !name.starts_with('?') => Some(0),
        Source::Windows => windows(name).map(Builtin::pops),
        _ => None,
    }
}

fn library(crt: Crt, name: &str) -> Option<Builtin> {
    let function = match name {
        // These two are not `toupper` and `tolower` with an underscore. They shift any value by the distance of the cases.
        "_toupper" => integer(convert::shift_up),
        "_tolower" => integer(convert::shift_down),
        // Without the underscore it is the one of C99, which no DLL before the universal CRT exports
        "snprintf" => integer(printf::standard::<false>),
        // The DLLs before the universal CRT export `_vsnprintf` under this name too
        "vsnprintf" if crt == Crt::Universal => integer(printf::standard::<true>),
        _ => lookup(name.trim_start_matches('_'))?,
    };
    Some(c_library(crt, function))
}

/// The callers of the C library take their arguments off the stack.
fn c_library(crt: Crt, (returns, function): (Returns, Function)) -> Builtin {
    Builtin {
        function,
        returns,
        crt,
        pops: 0,
    }
}

fn windows(name: &str) -> Option<Builtin> {
    let (arguments, function) = crate::win32::lookup(name)?;
    Some(Builtin {
        function,
        returns: Returns::Int,
        crt: Crt::Universal,
        pops: 4 * arguments,
    })
}

/// The functions of the C library, without the leading underscores of their names.
fn lookup(name: &str) -> Option<(Returns, Function)> {
    Some(match name {
        "memcpy" | "memmove" => integer(memory::memcpy),
        "memset" => integer(memory::memset),
        "memcmp" => integer(memory::memcmp),
        "memchr" => integer(memory::memchr),
        "memcpy_s" => integer(secure::memcpy_s),
        "memmove_s" => integer(secure::memmove_s),
        "qsort" => integer(sort::qsort),
        "bsearch" => integer(sort::bsearch),
        "malloc" => integer(heap::malloc),
        "calloc" => integer(heap::calloc),
        "realloc" => integer(heap::realloc),
        "recalloc" => integer(heap::recalloc),
        "msize" => integer(heap::msize),
        "free" => integer(|_, _| Ok(Value::Int(0))),
        "strdup" => integer(heap::strdup::<1>),
        "wcsdup" => integer(heap::strdup::<2>),
        "errno" => integer(|guest, _| Ok(Value::Int(errno_at(guest)?))),
        "tolower" => integer(convert::tolower),
        "toupper" => integer(convert::toupper),
        "isalnum" => integer(convert::isalnum),
        "isalpha" => integer(convert::isalpha),
        "isdigit" => integer(convert::isdigit),
        "islower" => integer(convert::islower),
        "isspace" => integer(convert::isspace),
        "isupper" => integer(convert::isupper),
        "towlower" => integer(classes::towlower),
        "towupper" => integer(classes::towupper),
        "iswalnum" => integer(classes::iswalnum),
        "iswalpha" => integer(classes::iswalpha),
        "iswdigit" => integer(classes::iswdigit),
        "iswlower" => integer(classes::iswlower),
        "iswspace" => integer(classes::iswspace),
        "iswupper" => integer(classes::iswupper),
        "abs" => integer(convert::abs),
        "rand" => integer(convert::rand),
        "srand" => integer(convert::srand),
        _ => {
            return strings(name)
                .or_else(|| numbers(name))
                .or_else(|| math::math(name));
        }
    })
}

fn strings(name: &str) -> Option<(Returns, Function)> {
    Some(match name {
        "strtok" => integer(token::strtok),
        "wcstok" => integer(token::wcstok),
        "strtok_s" => integer(token::strtok_s::<1>),
        "wcstok_s" => integer(token::strtok_s::<2>),
        "strlen" => integer(string::strlen::<1>),
        "wcslen" => integer(string::strlen::<2>),
        "strnlen" => integer(string::strnlen::<1>),
        "wcsnlen" => integer(string::strnlen::<2>),
        "strcpy" => integer(string::strcpy::<1>),
        "wcscpy" => integer(string::strcpy::<2>),
        "strncpy" => integer(string::strncpy::<1>),
        "wcsncpy" => integer(string::strncpy::<2>),
        "strcat" => integer(string::strcat::<1>),
        "wcscat" => integer(string::strcat::<2>),
        "strncat" => integer(string::strncat::<1>),
        "wcsncat" => integer(string::strncat::<2>),
        "strchr" => integer(string::strchr::<1>),
        "wcschr" => integer(string::strchr::<2>),
        "strrchr" => integer(string::strrchr::<1>),
        "wcsrchr" => integer(string::strrchr::<2>),
        "strstr" => integer(string::strstr::<1>),
        "wcsstr" => integer(string::strstr::<2>),
        "strcmp" => integer(string::strcmp::<1>),
        "wcscmp" => integer(string::strcmp::<2>),
        "strncmp" => integer(string::strncmp::<1>),
        "wcsncmp" => integer(string::strncmp::<2>),
        "stricmp" => integer(string::stricmp::<1>),
        "wcsicmp" => integer(string::stricmp::<2>),
        "strnicmp" => integer(string::strnicmp::<1>),
        "wcsnicmp" => integer(string::strnicmp::<2>),
        "strspn" => integer(string::strspn::<1>),
        "wcsspn" => integer(string::strspn::<2>),
        "strcspn" => integer(string::strcspn::<1>),
        "wcscspn" => integer(string::strcspn::<2>),
        "strpbrk" => integer(string::strpbrk::<1>),
        "wcspbrk" => integer(string::strpbrk::<2>),
        "strlwr" => integer(string::strlwr::<1>),
        "wcslwr" => integer(string::strlwr::<2>),
        "strupr" => integer(string::strupr::<1>),
        "wcsupr" => integer(string::strupr::<2>),
        "strcpy_s" => integer(secure::strcpy_s::<1>),
        "wcscpy_s" => integer(secure::strcpy_s::<2>),
        "strncpy_s" => integer(secure::strncpy_s::<1>),
        "wcsncpy_s" => integer(secure::strncpy_s::<2>),
        "strcat_s" => integer(secure::strcat_s::<1>),
        "wcscat_s" => integer(secure::strcat_s::<2>),
        "strncat_s" => integer(secure::strncat_s::<1>),
        "wcsncat_s" => integer(secure::strncat_s::<2>),
        "strlwr_s" => integer(secure::strlwr_s::<1>),
        "wcslwr_s" => integer(secure::strlwr_s::<2>),
        "strupr_s" => integer(secure::strupr_s::<1>),
        "wcsupr_s" => integer(secure::strupr_s::<2>),
        "sprintf" => integer(printf::sprintf::<1, false>),
        "vsprintf" => integer(printf::sprintf::<1, true>),
        "swprintf" => integer(printf::sprintf::<2, false>),
        "vswprintf" => integer(printf::sprintf::<2, true>),
        "snprintf" => integer(printf::snprintf::<1, false>),
        "vsnprintf" => integer(printf::snprintf::<1, true>),
        "snwprintf" => integer(printf::snprintf::<2, false>),
        "vsnwprintf" => integer(printf::snprintf::<2, true>),
        "sprintf_s" => integer(printf::sprintf_s::<1, false>),
        "vsprintf_s" => integer(printf::sprintf_s::<1, true>),
        "swprintf_s" => integer(printf::sprintf_s::<2, false>),
        "vswprintf_s" => integer(printf::sprintf_s::<2, true>),
        "snprintf_s" => integer(printf::snprintf_s::<1, false>),
        "vsnprintf_s" => integer(printf::snprintf_s::<1, true>),
        "snwprintf_s" => integer(printf::snprintf_s::<2, false>),
        "vsnwprintf_s" => integer(printf::snprintf_s::<2, true>),
        "stdio_common_vsprintf" => integer(printf::common_vsprintf::<1>),
        "stdio_common_vswprintf" => integer(printf::common_vsprintf::<2>),
        "stdio_common_vsprintf_s" => integer(printf::common_vsprintf_s::<1>),
        "stdio_common_vswprintf_s" => integer(printf::common_vsprintf_s::<2>),
        "stdio_common_vsnprintf_s" => integer(printf::common_vsnprintf_s::<1>),
        "stdio_common_vsnwprintf_s" => integer(printf::common_vsnprintf_s::<2>),
        _ => return None,
    })
}

/// Conversions between numbers and text. `long` is 32 bits, so the `l` forms are the `int` ones.
fn numbers(name: &str) -> Option<(Returns, Function)> {
    Some(match name {
        "atoi" | "atol" => integer(convert::atoi::<1>),
        "wtoi" | "wtol" => integer(convert::atoi::<2>),
        "atof" => double(convert::atof::<1>),
        "wtof" => double(convert::atof::<2>),
        "strtod" => double(convert::strtod::<1>),
        "wcstod" => double(convert::strtod::<2>),
        "strtol" => integer(convert::strtol::<1, true>),
        "wcstol" => integer(convert::strtol::<2, true>),
        "strtoul" => integer(convert::strtol::<1, false>),
        "wcstoul" => integer(convert::strtol::<2, false>),
        "itoa" | "ltoa" => integer(secure::itoa::<1, true>),
        "itow" | "ltow" => integer(secure::itoa::<2, true>),
        "ultoa" => integer(secure::itoa::<1, false>),
        "ultow" => integer(secure::itoa::<2, false>),
        "itoa_s" | "ltoa_s" => integer(secure::itoa_s::<1, true>),
        "itow_s" | "ltow_s" => integer(secure::itoa_s::<2, true>),
        "ultoa_s" => integer(secure::itoa_s::<1, false>),
        "ultow_s" => integer(secure::itoa_s::<2, false>),
        _ => return None,
    })
}
