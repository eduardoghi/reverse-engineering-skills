//! Effects of Delphi 5 RTL helpers measured on the runtime package of the corpus.
//!
//! The decorated name of a helper such as `@System@@LStrAsg$qqrv` says nothing about its
//! registers or stack, so its effect comes from measurement. Only the names of the rows were
//! checked against a public copy of the Delphi 5 `System` unit. No public source of the code was
//! used, so every field is empirical (`measured`, not `independent`).
//!
//! A row holds only facts that the bytes of the routine itself decide, and applies only where
//! those bytes are the measured ones. It is looked up by the export name at the call target
//! and then checked against the SHA-256 of the first `span` bytes of the target, which cover
//! every instruction of the measured flow. Bytes alone do not identify the version, since
//! `TryFinallyExit` of Delphi 2009 to 12 has the bytes of the Delphi 5 row, so a row also needs
//! the marks of a Delphi 5 runtime in the image ([`version_evidence`]), a heuristic checked on
//! public sources and one package, not a general identification of the version. Without them, or
//! with other bytes, the callee keeps the conservative effect. An import has no bytes here.
//!
//! Rules of the measurement (`measure`). The flow of the routine is complete, has no open
//! path and no trap, and lies wholly in its span. A frame transition of a frame the routine
//! does not hold is allowed, since `TryFinallyExit` unlinks the frame of its caller.
//!
//! - `pops` is the agreeing immediate of the normal `ret` instructions, when the routine has no
//!   jump to another function.
//! - `kept` marks EBX, ESI, EDI and EBP that a routine without calls, jumps to other functions
//!   and exception frames never writes.
//! - `unrestored` marks the ones it writes while it cannot give their entry value back
//!   (`body::BodyFacts::unrestored`).
//!
//! Nothing about results or about not returning is recorded. Whether a helper leaves a value
//! in EAX is not a property of its bytes, and the routines measured without a reachable `ret`
//! end in calls to other modules, whose effect the bytes do not decide.

use super::body::{BodyRefusal, SAVED, read_facts};
use crate::cfg::{CfgBudget, CfgError, Flow, FlowStatus, OverlapResolution};
use crate::claim;
use crate::code_index::ExportFunction;
use crate::sha256::Sha256;
use crate::x86::GprMask;
use crate::{Budget, Error, PeView, Rva};

/// One measured helper.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RtlRow {
    /// Decorated name of the export.
    pub name: &'static [u8],
    /// Bytes from the start of the routine that the digest covers.
    pub span: u32,
    pub digest: [u8; 32],
    /// Bytes the routine removes besides the return address.
    pub pops: Option<u16>,
    /// Bits over `SAVED` (EBX, ESI, EDI, EBP) the routine keeps.
    pub kept: u8,
    /// Bits over `SAVED` the routine writes with no instruction that may restore them.
    pub unrestored: u8,
}

/// The measured rows, sorted by name. Measured on the Delphi 5 runtime package of the corpus
/// (package C), one row per exported `@System@@` helper that the rules of this module accept and
/// that the public `System` unit of Delphi 5 declares. A helper of the package without that
/// public counterpart may be a change of whoever built it, so it has no row. The digest is the
/// only trace of the bytes.
#[rustfmt::skip]
pub static ROWS: &[RtlRow] = &[
    measured(b"@System@@AStrCmp$qqrv", 111, "75e423c4dbef6c4af6c3970cc2c2c2b3b3bd0b78e2e85435a1141b81419bd7eb", Some(0), 0xc, 0x0),
    measured(b"@System@@AbstractError$qqrv", 25, "65bd822f85390d97966426ebcdee0cee4613762f5877baa0db7f47916243bf7d", None, 0x0, 0x0),
    measured(b"@System@@AddRef$qqrv", 10, "10c46765a84608ab42a83baefc131573d0554a3f7cf5b8b0b74287b313dd4812", None, 0x0, 0x0),
    measured(b"@System@@AddRefRecord$qqrv", 42, "a5db3ccd4bcb8108f2ea341433e94aa642bf2d88e90ef3130ed305bddf35d684", Some(0), 0x0, 0x0),
    measured(b"@System@@AfterConstruction$qqrv", 8, "3fa0bad1ce15464837f58473cdeafa49c35abb6bcc33274bbda6b3c2b94fe12d", Some(0), 0x0, 0x0),
    measured(b"@System@@Assign$qqrrpvr28System@%SmallString$iuc$255%", 86, "58e8fe8993d294571c4a573a6c1cf43024b93c9bcd228be82e3e6215495b8b87", Some(0), 0xf, 0x0),
    measured(b"@System@@BeforeDestruction$qqrv", 15, "96ccfa6a173bc58cdabd5ee4dbbed8ad9af7d2ec4e6c282cdfb109788c85d1da", Some(0), 0x0, 0x0),
    measured(b"@System@@BlockRead$qqrv", 99, "869c3523a69cb7e4c24a7dec6ef435bbb72e02fdf223ec8949c2a7d248b9cbf7", Some(4), 0x0, 0x0),
    measured(b"@System@@BlockWrite$qqrv", 98, "0665cbf582fc0c1a38b35a0afe1ade4a54897cf99a12e1d893e5d4b8413e127b", Some(4), 0x0, 0x0),
    measured(b"@System@@COS$qqrv", 13, "e3d528c9114bff220fce87ec3cdc45cc3a05234d8d6788c167709ffca52c1b5c", Some(0), 0xf, 0x0),
    measured(b"@System@@ChDir$qqrx17System@AnsiString", 28, "36e5a951964d68b538c096a37850d2426391a593735882515cf69b6badc4a36d", Some(0), 0x0, 0x0),
    measured(b"@System@@ClassCreate$qqrv", 41, "998b351065210b18096ca4fcb19f2b78f9f71d187113f05b7abcd0501cd3ecb9", Some(0), 0x0, 0x0),
    measured(b"@System@@ClassDestroy$qqrv", 6, "a79ccb0c3c877b3c21c775dc0f20b91c63346c410a0f5a4e72995363015b6389", Some(0), 0x0, 0x0),
    measured(b"@System@@Close$qqrv", 58, "cc45e0858b116c1bee9a552ab2cfd118acfe312d358e88f13e456551802b51e1", Some(0), 0x0, 0x0),
    measured(b"@System@@Copy$qqrv", 64, "1da7dd00c623bd9207b952980de97bc36f5d3f644e9a8e7026abb94561d4b6b0", Some(4), 0x9, 0x0),
    measured(b"@System@@CopyObject$qqrv", 20, "e0a3aff5cefdd27904d70ab82f6392f8190c134c5a806cab65a309c5f4d7b2b9", Some(4), 0x0, 0x0),
    measured(b"@System@@Delete$qqrv", 45, "bc1e1a47838dd4743ec09a7bd541e0c63e2371eaa7dea716e336734ae0001cd1", Some(0), 0x9, 0x0),
    measured(b"@System@@Dispose$qqrv", 13, "4b6932d5e57fcac84c9ef68bf376a8d79249ffe76a9e7ffd549c41730daa527d", Some(0), 0x0, 0x0),
    measured(b"@System@@DynArrayAddRef$qqrv", 9, "76678f37da0dba5cd8915a7fc435715462be3f219db8cdcefeae3e9a2b3ecc4a", Some(0), 0xf, 0x0),
    measured(b"@System@@DynArrayAsg$qqrv", 39, "e59f32ef1727ecdaf82091fd6708d0f8f7939175d295d11ff24f52078835e8d7", Some(0), 0x0, 0x0),
    measured(b"@System@@DynArrayClear$qqrrpvpv", 58, "4e7883f6a36b8f29d047d0ccdf2e949225ca411768f28985304c17001210de45", Some(0), 0x0, 0x0),
    measured(b"@System@@DynArrayCopy$qqrpvt1rpv", 23, "1680688ec3299111b8bcf8114efa2162bfffefb7d3b7c97f426a5dedfc609a00", Some(0), 0x0, 0x0),
    measured(b"@System@@DynArrayCopyRange$qqrpvt1iirpv", 243, "2f4ad1923b3772b5622c6b04f1ebc3aefde575c4aaee2ed645227e975900aa7f", Some(8), 0x0, 0x0),
    measured(b"@System@@DynArrayHigh$qqrv", 7, "715541aa8558d17d77879890b142f0be8de71465f8ee20990468752386974dc0", Some(0), 0x0, 0x0),
    measured(b"@System@@DynArrayLength$qqrv", 8, "99d7e25e4a5e9ebfb91e85f92ec577ca925299bb3358b56c22ed6b662ed0c303", Some(0), 0xf, 0x0),
    measured(b"@System@@DynArraySetLength$qqrv", 11, "b02c64fe7ecb04307b20395a1124a45066ad10a8f5f5440a8d44e3108358bafb", Some(0), 0x0, 0x0),
    measured(b"@System@@EXP$qqrv", 23, "4e03d3d3bce17194f4a6d6bc51cd4d89299578a642d3fd4686008c5e6c6e6f85", Some(0), 0xf, 0x0),
    measured(b"@System@@EofFile$qqrv", 81, "4ed1f3a3202c2e7892e17e54bb9fe8ae0eb1cca0f76ef1111c84fd633abeb842", Some(0), 0x0, 0x0),
    measured(b"@System@@EofText$qqrv", 50, "7b108878962c594b62e6bcde4fb07fe16434b65e28813da102e8f667b3788a72", Some(0), 0x0, 0x0),
    measured(b"@System@@Eoln$qqrv", 59, "b9d6c2f71e3b5b2452202d837ee1c400b314db469789e8ddcc8cc390eb5fc00f", Some(0), 0x0, 0x0),
    measured(b"@System@@Erase$qqrv", 46, "ec59cfdb2f5c0778d46f06b805e4134b89211a53bb899e6fecd673fac7202186", Some(0), 0x0, 0x0),
    measured(b"@System@@FRAC$qqrv", 28, "4750a539ad9a2f515470994bbfbb6102e99d09b38e214b1512353aca6efe4b1d", Some(0), 0xf, 0x0),
    measured(b"@System@@Fail$qqrv", 12, "ec13e31aa53bc871be8d917edbd3d7a972d36cf9d53bb681be7aa5000c124170", Some(0), 0x0, 0x0),
    measured(b"@System@@FilePos$qqrv", 67, "6f392365b3be79c7f600951c1fcd457d26fc925f430211ee6c677211ea81d414", Some(0), 0x0, 0x0),
    measured(b"@System@@FileSize$qqrv", 63, "4e45cfc069bbde5441701315c42fb178eaee6b90d5cf8e669144268b7e57d595", Some(0), 0x0, 0x0),
    measured(b"@System@@FillChar$qqrv", 31, "bb31e6f862afaf432c02b27caef298770fcec26708b28242e120f1767bdd5277", Some(0), 0xb, 0x0),
    measured(b"@System@@Finalize$qqrv", 10, "e62dc6f6b74df30a7606deced26d80c83a36e6bd2aa5a8dd8723d4cdd1e16833", None, 0x0, 0x0),
    measured(b"@System@@FinalizeRecord$qqrv", 44, "c7265037ed50dc4b56ebcc0af292e2c91c9836f2f19e05f1883f32a725f7a3d9", Some(0), 0x0, 0x0),
    measured(b"@System@@FindDynaClass$qqrv", 20, "d9cd4052656b313e77f3d183ee5120bb24029d0ca383272a875616a007177e60", None, 0x0, 0x0),
    measured(b"@System@@FindDynaInst$qqrv", 22, "969be5e9cef373692de8d43a20ad363c3a5fed23676dd038082f6f509f9b97cd", None, 0x0, 0x0),
    measured(b"@System@@Flush$qqrrpv", 37, "3afd78fa14bbca868d5f64ed498155ad423c83975759dfe8e2b5c1e651cc8ddb", None, 0x0, 0x0),
    measured(b"@System@@FreeMem$qqrv", 389, "8f1dcad3c4848808ce293edc98311cae8324bebb8b81537e758e64888b8b1465", None, 0x0, 0x0),
    measured(b"@System@@GetMem$qqrv", 413, "a4df7f7f74a422e238989cbacc92af361c6931d160bca62568aca01384507131", None, 0x0, 0x0),
    measured(b"@System@@Halt$qqrv", 11, "ff6a9ae5d0d51f82fdc34f527972ad0adcca69535e69ee63bba77de5e3986921", None, 0x0, 0x0),
    measured(b"@System@@Halt0$qqrv", 243, "da3c02a25c4b68ab04bbf7846467a9257a8a8608a1fa2b485836ab7a2a325d9e", None, 0x0, 0x9),
    measured(b"@System@@HandleFinally$qqrv", 54, "cab44efd350b45860b7bc96c26ed03d7febcc83a9f903ee54d97ded2bb8294bf", Some(0), 0x0, 0x0),
    measured(b"@System@@INT$qqrv", 24, "9e45fcc08b537e8e781287eb1f40f18742b7ec5b6d82f2fc99d5bde3b8677086", Some(0), 0xf, 0x0),
    measured(b"@System@@InitImports$qqrv", 30, "6e957fa72bc35927ebe8100e207eae7890669d29b82c1a6698d6f5723b1aef5c", Some(0), 0xc, 0x0),
    measured(b"@System@@InitResStringImports$qqrv", 28, "8d7b04eccf2f13efb5df2a47b7605e9f12e7ba2a7a6b5602668d6975cbe4b7d6", Some(0), 0x0, 0x0),
    measured(b"@System@@InitResStrings$qqrv", 26, "de1361604deff9d75eea665af29906aba395dce2ccfae5bc9597dbbe842eefce", Some(0), 0x0, 0x0),
    measured(b"@System@@InitWideStrings$qqrv", 26, "41af99df26e16192956fecab96fe9e4b26d96e022adf3b7758189a01d953b885", Some(0), 0x0, 0x0),
    measured(b"@System@@Initialize$qqrv", 10, "fb4019a0e6385c0b73e9d4e9dc9ed7aa630c1167f6c8fadd5303719bfcc04d58", None, 0x0, 0x0),
    measured(b"@System@@InitializeRecord$qqrv", 42, "f894a1e0399d8c0283b20988aead4496a37ae687e6288ac82cedfcc0e1678bea", Some(0), 0x0, 0x0),
    measured(b"@System@@Insert$qqrv", 101, "0381968297fc172dd8dee2190e5292a3971f0f54e1d39a99f578a74d794d60cb", Some(4), 0x8, 0x0),
    measured(b"@System@@IntfAddRef$qqrx35System@%DelphiInterface$t8IUnknown%", 11, "0103225d05ee5a2e28e49abcd782e1a622e1252acc9e62cf478bd2e91fa9b7bc", Some(0), 0x0, 0x0),
    measured(b"@System@@IntfClear$qqrr35System@%DelphiInterface$t8IUnknown%", 21, "99f30432fbf1a3fad034a00fc31608465ef0638a76f9fe049f1c03ded1a31578", Some(0), 0x0, 0x0),
    measured(b"@System@@IntfCopy$qqrr35System@%DelphiInterface$t8IUnknown%x35System@%DelphiInterface$t8IUnknown%", 27, "454612382a161b7fc83e4b86323432b9d6c30bc72c695c0fac99afde63158241", Some(0), 0x0, 0x0),
    measured(b"@System@@IntfVarCall$qv", 1, "ae3f4619b0413d70d3004b9131c3752153074e45725be13b9a148978895e359e", Some(0), 0xf, 0x0),
    measured(b"@System@@IsClass$qqrv", 21, "cd4b90998c3988d30def0f4721b99bfb146620c2eb7b67859beb79eb9963a16b", Some(0), 0xf, 0x0),
    measured(b"@System@@LGetDir$qqrucr17System@AnsiString", 118, "9ba10f24bc173ac1a90024b83b95348d807731ed9aa8378c9592337ab3510b9f", Some(0), 0x0, 0x0),
    measured(b"@System@@LStrAddRef$qqrv", 15, "cd29a8500a66b5a4e209c94630c3ec262838190bbd19f439ab97d804535c5481", Some(0), 0xf, 0x0),
    measured(b"@System@@LStrArrayClr$qqrv", 47, "71475221776943c1f883c57531653474b901bc6284daff9c2208471f8826b4d5", Some(0), 0x0, 0x0),
    measured(b"@System@@LStrAsg$qqrv", 67, "3ee4eac0398a9a71b838b2e9d029cc82a16ead94604be8cd8a23aaa080e4abf6", Some(0), 0x0, 0x0),
    measured(b"@System@@LStrCat$qqrv", 68, "bb0a97c9e8582f38d674c1c0396e7d9c23f515588243edc08a637153024c01f0", None, 0x0, 0x0),
    measured(b"@System@@LStrCat3$qqrv", 115, "a7cd24f33665d10dd3b443c8e24105ea97e746ef4662f2b3ad242d149eb2afd0", None, 0x0, 0x0),
    measured(b"@System@@LStrClr$qqrr17System@AnsiString", 35, "1cf98b72d78d46c8512dfd24929debe65390db284cda2f462fc32a2a7962b101", Some(0), 0x0, 0x0),
    measured(b"@System@@LStrCmp$qqrv", 162, "fec07dae772378f8b49d8d255608b962ef8d0518e9f941cc17ce0b1337fdaf17", Some(0), 0x8, 0x0),
    measured(b"@System@@LStrCopy$qqrv", 63, "17300dd79495f8a66cdc8741e49458fe023c6f47251ae1469be661e808bdf50e", Some(4), 0x0, 0x0),
    measured(b"@System@@LStrDelete$qqrv", 72, "ee285147a51e00a36f53f4a22815c750d12486b099f178b17c2a96b11dd793d3", Some(0), 0x0, 0x0),
    measured(b"@System@@LStrFromArray$qqrr17System@AnsiStringpci", 23, "b6baa14bd4d809e70f600e4d813a6322d0ea1433e39cbe4e023a8083426b6515", None, 0x0, 0x0),
    measured(b"@System@@LStrFromChar$qqrr17System@AnsiStringc", 15, "340372786667c3f626ad089ebf8d2f6c23e1d8e06da17dc6c4ac7e29a13a6a6e", Some(0), 0x0, 0x0),
    measured(b"@System@@LStrFromPChar$qqrr17System@AnsiStringpc", 44, "600a79f99e485075520bea74ebdc91a253e7a5d262de3efb0c51413f048cb909", None, 0x0, 0x0),
    measured(b"@System@@LStrFromPCharLen$qqrr17System@AnsiStringpci", 46, "5fbca43b249686b3d8c23e084b973da9f723832287e5173b1f824955c5a4b485", Some(0), 0x0, 0x0),
    measured(b"@System@@LStrFromPWChar$qqrr17System@AnsiStringpb", 56, "7575e611a928edc39cdc9d3cb1f43191abb8315b1b85dc08570a1f6f048f0ce9", None, 0x0, 0x0),
    measured(b"@System@@LStrFromPWCharLen$qqrr17System@AnsiStringpbi", 143, "2eb80e35e2373d5292c2c4fe23fe393e00c2f21b68c73812235087b02870af81", Some(0), 0x0, 0x0),
    measured(b"@System@@LStrFromString$qqrr17System@AnsiStringrx28System@%SmallString$iuc$255%", 10, "a0df40bd8608477ad1d83f1f118e1a2279390d2cb214724d118be87cdaa06ea9", None, 0x0, 0x0),
    measured(b"@System@@LStrFromWArray$qqrr17System@AnsiStringpbi", 24, "316b0477418bb35582ce38368adde23583f1c8389258944f25842eabb98cda94", None, 0x0, 0x0),
    measured(b"@System@@LStrFromWChar$qqrr17System@AnsiStringb", 15, "3ead19a24b0616d9341ea636196008dd5f02c0c46d4fd044c3395a3c80aa3b13", Some(0), 0x0, 0x0),
    measured(b"@System@@LStrFromWStr$qqrr17System@AnsiStringx17System@WideString", 16, "2d14ce06239a9635aa98fa10ad2f40bcf85a60a6364459cc630167263282caf0", None, 0x0, 0x0),
    measured(b"@System@@LStrInsert$qqrv", 91, "f9c048c226dad0e334096350534f4d3bf314a6bf8116d62104907d486290a57a", Some(0), 0x0, 0x0),
    measured(b"@System@@LStrLAsg$qqrv", 41, "f3b996dbe980f7a430f0aa0dc0fd5a2466925e6df6a18e5c5d3b84d34a964dca", Some(0), 0x0, 0x0),
    measured(b"@System@@LStrLen$qqrv", 8, "99d7e25e4a5e9ebfb91e85f92ec577ca925299bb3358b56c22ed6b662ed0c303", Some(0), 0xf, 0x0),
    measured(b"@System@@LStrOfChar$qqrv", 42, "f1a5d401c2b2b8d57a25b198e88c77fd3b9f7062d02d810de6608f4dd61bd755", Some(0), 0x0, 0x0),
    measured(b"@System@@LStrPos$qqrv", 69, "3f6b9dbff6ef38c30bf3274b3957f6aa36e45226a5b5051ce41a6a76345ba6ff", Some(0), 0x8, 0x0),
    measured(b"@System@@LStrSetLength$qqrv", 112, "1675b3f01d6c8bc92b91203ebb0e57bd667cf7f0e547e9a26738281c9469ba57", Some(0), 0x0, 0x0),
    measured(b"@System@@LStrToPChar$qqrv", 12, "88e017f76a743cb00db807b44fa6b6d78f34df29c789906473fe9b648d321284", Some(0), 0xf, 0x0),
    measured(b"@System@@LStrToString$qqrv", 34, "c5c4431ad3812d92c3d4a55b69df0eca1cd4144ec59e908be4a194bd67c7a325", Some(0), 0x0, 0x0),
    measured(b"@System@@Mark$qqrv", 8, "678af72a22528b21d1c5aa9985684c250dd39c58f92c706bb5ee2b636bed64bc", Some(0), 0x0, 0x0),
    measured(b"@System@@MkDir$qqrx17System@AnsiString", 30, "109056ff3637f55b938d520b8803788e7c063771f7856c3e42554f77a23ebdda", Some(0), 0x0, 0x0),
    measured(b"@System@@New$qqrv", 19, "cd336072dd7f858d77f8cb9886ecf06aedc079b1135129c9b5939c32aa8f672d", Some(0), 0x0, 0x0),
    measured(b"@System@@NewAnsiString$qqrv", 48, "08b7759c7009d58cec7633c633483aca07988309042dc6a385587cefe414aac6", Some(0), 0x0, 0x0),
    measured(b"@System@@ObjCopy$qqrv", 35, "f21a66936736dae3d409dca420cc91fa80243ac51547b5f0b779316f3cb68733", Some(0), 0x8, 0x0),
    measured(b"@System@@ObjSetup$qqrv", 95, "442aa324c248b1e00adffa24cc947eb043abda868d312fe6647eb7ddf0b134b9", Some(0), 0x0, 0x0),
    measured(b"@System@@OleVarFromLStr$qqrr17System@OleVariantx17System@AnsiString", 32, "acf4dd30bdbb847e713fb318b8986eece92cba2d1f6a82c5c7976f50b91c0d2b", None, 0x0, 0x0),
    measured(b"@System@@OleVarFromPStr$qqrr17System@OleVariantrx28System@%SmallString$iuc$255%", 79, "9a79a6867ad8c86ae275b276ba2685414642850c4d8b3880d62dbd57ddf5ea1d", Some(0), 0x0, 0x0),
    measured(b"@System@@PStrCat$qqrv", 39, "fdc869d488c57853365dd5a2e75cfd2d57c0262e4c7e3a8450a85eda4218b33e", Some(0), 0x9, 0x0),
    measured(b"@System@@PStrCmp$qqrv", 130, "5e4b2c96495f22d7a12dac8d2eee0d99065b9edb74b9193d3bd0b02813b07ab7", Some(0), 0x8, 0x0),
    measured(b"@System@@PStrCpy$qqrv", 28, "511c651585764ea14a2bdd6c9aabccf946cbd5ad74d1db188481d37b36236556", Some(0), 0x9, 0x0),
    measured(b"@System@@PStrNCat$qqrv", 47, "5be2ff2a0eae6b04b6ec05d30d696764d7cf7813a353d4a35071082686a8aae1", Some(0), 0x9, 0x0),
    measured(b"@System@@PStrNCpy$qqrv", 47, "4c01d1f8c7c188f996e880b6879d82ea7df71ba673a70b8f81779065dac68964", Some(0), 0x9, 0x0),
    measured(b"@System@@PackageLoad$qqrpx23System@PackageInfoTable", 111, "5a2f840d938ce92e8abc8b1de26c2502dbc2e68b62d726014c6afdda1b5327fc", Some(0), 0x0, 0x0),
    measured(b"@System@@PackageUnload$qqrpx23System@PackageInfoTable", 111, "cb4a59209733529f95bf4a9a12944a408b2b246621dcaed030da06f5fdf262c6", Some(0), 0x0, 0x0),
    measured(b"@System@@Pos$qqrv", 62, "2a6a1d2fd5c8bc0f4868940d91b7da069db4d5d4ed40580fd8e31a23a233768c", Some(0), 0x8, 0x0),
    measured(b"@System@@Pow10$qqrv", 154, "09b69678dafe9f2e96313482784ac2d6777b40d0d98c12d1a2ba42e1d36bd6ca", Some(0), 0xf, 0x0),
    measured(b"@System@@ROUND$qqrv", 10, "8c144f1eac0c96ef3bd0218cfba1361deb4e41de9ab485b113a00fa178f5568f", Some(0), 0xf, 0x0),
    measured(b"@System@@RaiseAgain$qqrv", 81, "92a7b5ccdec3b9ac53b6f38e50784dd3b28ae47216cbc8e48d9ddbe4aa1753e0", Some(0), 0x0, 0xf),
    measured(b"@System@@RandExt$qqrv", 35, "8fd7b43f35231491dc0605f8421cb196b1a2b90d178bfb4f4a8f6375b6517e97", Some(0), 0xf, 0x0),
    measured(b"@System@@RandInt$qqrv", 22, "e0fec7c6dfde7ced6318f610e161eb4a0fb47e0927e8161ed84f98eff7bdec40", Some(0), 0xf, 0x0),
    measured(b"@System@@ReadCString$qqrv", 12, "b034d7dbbb638e6ee8453f6fa06a120c33aeaa98f136a273d953c29e6c0b2be7", Some(0), 0x0, 0x0),
    measured(b"@System@@ReadChar$qqrv", 115, "f23789f99dd25d7d897d6836a7b248a388c1ae982f3c89d6c9439d962ce69440", Some(0), 0x0, 0x0),
    measured(b"@System@@ReadExt$qqrv", 85, "9b75288bcd8daffcdf08d91d206aefa09477101b1b8f7778617e748e50af1d18", Some(0), 0x0, 0x0),
    measured(b"@System@@ReadInt64$qqrv", 85, "cad89f6bb635554d466b9318625a7937c00b1e54983eff43e3af369a6b20d39f", Some(0), 0x0, 0x0),
    measured(b"@System@@ReadLString$qqrv", 106, "e815461a61ce1b22d21de7f9d3d11452e7c3e25b9c34a309a1b1369ea6a0718b", Some(0), 0x0, 0x0),
    measured(b"@System@@ReadLn$qqrv", 40, "da23d851f6676ba2d6ab75da71241ee17f99b99a087865b885b390770d30f0df", Some(0), 0x0, 0x0),
    measured(b"@System@@ReadLong$qqrv", 85, "794b93da44b427bf368b577c324cbe37eefd193cb85b3a82b0f6b5d2ae74f5b8", Some(0), 0x0, 0x0),
    measured(b"@System@@ReadRec$qqrv", 74, "e8e3ff4f7596d3f286a647e267195788e663a3126a012d9b8d3ebcc0a977f836", Some(0), 0x0, 0x0),
    measured(b"@System@@ReadString$qqrv", 11, "1ce0cbf28c9600d3f6bb835fb164c5361499ade1ad493f64e10f805a8150fa1f", Some(0), 0x0, 0x0),
    measured(b"@System@@Real2Ext$qqrv", 45, "bb958be5c8a934f272df69e7ecf18559a39b2a0cf5f330d1756382413bfc8159", Some(0), 0xf, 0x0),
    measured(b"@System@@ReallocMem$qqrv", 365, "c220610ff36c4a502052ce45f84e6651e5b30545f0f04326558f8db7d483b6ef", None, 0x0, 0x0),
    measured(b"@System@@Release$qqrv", 8, "776b6884b5832d91deac60f5bcefc9e976c977cece4928f34c9a50a8de3fadbd", Some(0), 0x0, 0x0),
    measured(b"@System@@Rename$qqrv", 81, "38cd5a0b817547921606f513026b01dc4c945733c35e37c3c715bf53fcb57ae6", None, 0x0, 0x0),
    measured(b"@System@@RmDir$qqrx17System@AnsiString", 28, "95d36b3f62cb414a2962f4f7ce19ef03369faa174db00b983b1ddfb2f124ab78", Some(0), 0x0, 0x0),
    measured(b"@System@@Run0Error$qqrv", 7, "432b2bd761d64f8672db4a483ae7917577f88890135a14b3bc6ed3c50e840d5f", None, 0x0, 0x0),
    measured(b"@System@@RunError$qqrv", 11, "a76d7a4b774212e410b4ac69550902370eaa474f995d20308911828f7accd067", None, 0x0, 0x0),
    measured(b"@System@@SGetDir$qqrucr28System@%SmallString$iuc$255%xi", 116, "99530f973182859b396ce85b142c2d81b63424f4696adee1798ab41afa997d25", Some(0), 0x0, 0x0),
    measured(b"@System@@SIN$qqrv", 13, "fae26cc69d8f8d80b6724522df4b1cc2226cfdc176fc656b1a67522dbd53ee03", Some(0), 0xf, 0x0),
    measured(b"@System@@SeekEof$qqrv", 31, "989144706bb1652b172a96d34a6705df62eb53db12e987b4b443a26ddabc22c3", Some(0), 0x0, 0x0),
    measured(b"@System@@SeekEoln$qqrv", 37, "409e931f7fe12e44e7ea0e590d5eb39c05c4987de2b612a1d3ffee3533513fa4", Some(0), 0x0, 0x0),
    measured(b"@System@@SetElem$qqrv", 34, "abe8507d1e372357286ca65313262593adcc06d0c44a21b9fecfcabbb23e4bc2", Some(0), 0xa, 0x0),
    measured(b"@System@@SetEq$qqrv", 17, "8a8d1b8328d4dd9e6b8b85d7f92c6071ef67b1fde3dd033f633980dbe57c43b6", Some(0), 0x9, 0x0),
    measured(b"@System@@SetExpand$qqrv", 31, "bb2a6d83e2d770215d476d5fd55dab7fbfec3a090ea4d87f0fdb4bdade673a47", Some(0), 0x9, 0x0),
    measured(b"@System@@SetIntersect$qqrv", 11, "5f421191693e24d8ad6efbb260f69824f5092e24fdb51ba0a05cf4bb598b9dbc", Some(0), 0xf, 0x0),
    measured(b"@System@@SetIntersect3$qqrv", 24, "57b78270f2cd8fc02c68696ea37c74af2dff75a858cd9169ba00bebdeff835d2", Some(0), 0xc, 0x0),
    measured(b"@System@@SetLe$qqrv", 15, "7292ca200753248812307c43846c6266561f29c4d9d12246253389a69524dd6e", Some(0), 0xf, 0x0),
    measured(b"@System@@SetLength$qqrv", 3, "27426e77aefd6a96c2bf4b8704d28740049f9fe4aa0d25e20d6f495709f6a383", Some(0), 0xf, 0x0),
    measured(b"@System@@SetRange$qqrv", 86, "864348e8cae434bc72089b10de3cfd1779e1bf6d1408d0cb4205305c17d6324b", Some(0), 0x8, 0x0),
    measured(b"@System@@SetString$qqrv", 14, "e6c8d6b9ea53b04240c7d96a88ca2a867e33979299a2eeec6b5e9a5fabac3002", Some(0), 0x0, 0x0),
    measured(b"@System@@SetSub$qqrv", 13, "c589844a05de1c50e3866dd254a67526fbdc11248f6cc78426e82372cb470b5f", Some(0), 0xf, 0x0),
    measured(b"@System@@SetSub3$qqrv", 26, "93e9ec192dcf9ab7ab5c0491c60a0c434c8ac051d66fbdf85bb20d22c136f1f6", Some(0), 0xc, 0x0),
    measured(b"@System@@SetTextBuf$qqrv", 15, "c7fdab7ec96aace0eab2a65aeb5acf2b19e28b5ebabff844e04a27c4f89dfef7", Some(0), 0xf, 0x0),
    measured(b"@System@@SetUnion$qqrv", 11, "83ce43ac25fc0bda1c8af502592af39db80a659e839b340186ed0bca19633847", Some(0), 0xf, 0x0),
    measured(b"@System@@SetUnion3$qqrv", 24, "c433977d11a65dc485b09fc47cb287e33f36ed88964c25a9e4e8b23b8410490d", Some(0), 0xc, 0x0),
    measured(b"@System@@StartExe$qqrv", 47, "eb78535e0f586cdf3431844fdca809d28e9d5709867f6be481fd635e412d5a77", Some(0), 0x0, 0x0),
    measured(b"@System@@StartLib$qqrv", 161, "bf95abed6f9948f8d135c6ab03aac8d0d4f31a631474b214a8fa5e441e784f0a", None, 0x0, 0x0),
    measured(b"@System@@Str0Ext$qqrv", 12, "414bd5a160b3ff7643f69c7310773f14337e67d4453704a235577ce374e3cd2d", None, 0x0, 0x0),
    measured(b"@System@@Str0Int64$qqrj", 26, "b4f6614d00c4ca57927b30c784c9bf6cc96182d014d4b80164ac1f3281f62ccb", Some(8), 0x0, 0x0),
    measured(b"@System@@Str0Long$qqrv", 9, "b8ae03ab5fd4159f844b34d13652c936a5d3f412c9f643e56e9dc58802e2d4e5", None, 0x0, 0x0),
    measured(b"@System@@Str1Ext$qqrv", 7, "6d5a2a98eb7ffd12de143060bf65973e7f8388b506761ded80fa2aa3c8fc55b7", None, 0x0, 0x0),
    measured(b"@System@@Str2Ext$qqrv", 435, "9725911c4c1be016c3cfcfa18043b74cdc46e89df2f27312116ef008a63d2b63", Some(12), 0x0, 0x0),
    measured(b"@System@@StrInt64$qqrji", 189, "3739c36246937dca4f7a7a34817f3cbcb30951d5d3bc06543cbabe218f1f9fba", Some(8), 0x0, 0x0),
    measured(b"@System@@StrLong$qqrv", 95, "2d0c660ebecc000e052c207dd8e89658fe617de2ec188ad87d3456531c3fbb9d", Some(0), 0x8, 0x0),
    measured(b"@System@@TRUNC$qqrv", 26, "5349a7e68ff84d0995b140e457b668fc0fed8be9565e936b538ff41ee30da0d6", Some(0), 0xf, 0x0),
    measured(b"@System@@TryFinallyExit$qqrv", 21, "95e3a3de3b8c309b2cd294c66c4502492bf1a9c2e6fd790833486f02ee32aadb", Some(12), 0x0, 0x0),
    measured(b"@System@@ValExt$qqrv", 249, "0fe7354dae58b2410a29e482b0b2591bc8e5503632859b18681c08951b0d708e", Some(0), 0x0, 0x0),
    measured(b"@System@@ValInt64$qqrx17System@AnsiStringri", 546, "53e6796b0305c54ef819017842bde8cbd07f06bd61c11f5e866e8193ac8fd377", Some(0), 0x0, 0x0),
    measured(b"@System@@ValLong$qqrv", 203, "894525b206fa3a76b275518ad49f952eebcb68cfa959252c6a0f003cd5725fd0", Some(0), 0x8, 0x0),
    measured(b"@System@@VarAddRef$qqrv", 33, "d36d4d0ab0b270149e6c290b5abe2616a4794dd44d3d0bffea46131892dd6154", Some(0), 0x0, 0x0),
    measured(b"@System@@VarArrayGet$qr14System@Variantii", 145, "3361f62673c1646d074225ab900a88fc1009e8d5726f0ef6fa475efd8423f560", Some(0), 0x0, 0x0),
    measured(b"@System@@VarArrayPut$qr14System@Variantrx14System@Variantii", 451, "beb2f3dd6dc357a0a958a25c63dd94806d00171c0dfb59e8e2646b0ed99d810c", Some(0), 0x0, 0x0),
    measured(b"@System@@VarArrayRedim$qqrr14System@Varianti", 76, "6da0b224793ed3d82b7da086b7e9b23149efca95c72883889f2aaabedb5d54f3", Some(0), 0x0, 0x0),
    measured(b"@System@@VarCast$qqrr14System@Variantrx14System@Varianti", 706, "292c38c99eb491cc3fd2d167bc376e738d0e6278d43abb64dc55a823ce28ce00", Some(0), 0x0, 0x0),
    measured(b"@System@@VarCastOle$qqrr14System@Variantrx14System@Varianti", 36, "a753f01f7c67e573cb768d98dc200be4ebb18bf51d224420905b1f0812ceca57", Some(0), 0x0, 0x0),
    measured(b"@System@@VarClr$qqrv", 8, "14e585df14455e6207331b738f5e109b6cc13116df1cfed71c9e40958638e2ab", Some(0), 0x0, 0x0),
    measured(b"@System@@VarCopyNoInd$qqrv", 5, "e6845043f1c2e0f5d7a321bc748f0e76ec3b990fccf2b7c39734cdab167d1d08", None, 0x0, 0x0),
    measured(b"@System@@VarFromBool$qqrv", 29, "ef00bbea07e81fb59dfceed23c1a2be8bc95921355521c746c7c2bd022c0f780", Some(0), 0x0, 0x0),
    measured(b"@System@@VarFromCurr$qqrv", 23, "0e275f5569343c3eec7b9718291932bdcb967de38b068a80e0cc851395967d9f", Some(0), 0x0, 0x0),
    measured(b"@System@@VarFromDisp$qqrr14System@Variantx36System@%DelphiInterface$t9IDispatch%", 34, "1d3f516a047cc5ed4383526923f788fa3279573a36d4d7cbfb1be091dd5083a8", Some(0), 0x0, 0x0),
    measured(b"@System@@VarFromInt$qqrv", 24, "d6c734d930021e4455ce211c887e959a1e58c2afb003060b7c813546d1658208", Some(0), 0x0, 0x0),
    measured(b"@System@@VarFromIntf$qqrr14System@Variantx35System@%DelphiInterface$t8IUnknown%", 34, "ebf851a7bfc913822328c55457aa90fecc835cf0b2075b896cc55d88cdb34ca3", Some(0), 0x0, 0x0),
    measured(b"@System@@VarFromLStr$qqrr14System@Variantx17System@AnsiString", 64, "a1c09af4693baab7b825a15874cdd0be83672bb13a559ceec3b8a5153ad405c6", Some(0), 0x0, 0x0),
    measured(b"@System@@VarFromPStr$qqrr14System@Variantrx28System@%SmallString$iuc$255%", 79, "02a9fc3df10369188105c32e96ab6ae04b6ea1a3cdfb19eeef57a35cf8624fb0", Some(0), 0x0, 0x0),
    measured(b"@System@@VarFromReal$qqrv", 23, "e46f3a5e0e148bec019413c8bff1b2318677eaa57451d25e18483f6d93bab7b3", Some(0), 0x0, 0x0),
    measured(b"@System@@VarFromTDateTime$qqrv", 23, "a2d966fa84103e97250f3c8f06dcdd605e4eee99fccd1c99559babe81220998b", Some(0), 0x0, 0x0),
    measured(b"@System@@VarToBool$qqrv", 51, "4dd15fb80c8c452eaefb11c91702609e5ffa741c9f998709aad9343197679729", Some(0), 0x0, 0x0),
    measured(b"@System@@VarToCurr$qqrv", 90, "0443fae1addf918added5ca00fc5e2faf68929fb49e283351eecd9255d95a6c8", Some(0), 0x0, 0x0),
    measured(b"@System@@VarToInt$qqrv", 106, "cac2fd7ef88687ba29daaa1bf47e4102edc0502327b8c22fe7ba7d49e57e4524", Some(0), 0x0, 0x0),
    measured(b"@System@@VarToLStr$qqrr17System@AnsiStringrx14System@Variant", 57, "1a5673b00eb171a04ee9bdb1495761f493ee4304a9c8251d8a9dc85b02795230", None, 0x0, 0x0),
    measured(b"@System@@VarToPStr$qqrpvrx14System@Variant", 78, "96449ee22313944aa251ecf56bbb471fb29220972b2ae513b428a8f703bf7738", Some(0), 0x0, 0x0),
    measured(b"@System@@VarToReal$qqrv", 92, "654999f66528cb2020254877941ec91de0211733438d3e1823122e5e761dffdd", Some(0), 0x0, 0x0),
    measured(b"@System@@VarToWStr$qqrr17System@WideStringrx14System@Variant", 54, "a310a895961a60ec1229be22ed2dba10899b87494adb15e8c14f978972a3c093", None, 0x0, 0x0),
    measured(b"@System@@WStrArrayClr$qqrpvi", 33, "e749688fdc80187686f744d8cfb459882c0b033e2126b04ffeb95ca9c68d464b", Some(0), 0x0, 0x0),
    measured(b"@System@@WStrCat$qqrr17System@WideStringx17System@WideString", 95, "e4e2daa0591b3c9848b1d54859407698014fc49aa64965f5085826ede482daa8", Some(0), 0x0, 0x0),
    measured(b"@System@@WStrCat3$qqrr17System@WideStringx17System@WideStringt2", 100, "b334525626b6190815041bab492eb492d5f253740a5850980fac2ba577c16b22", Some(0), 0x0, 0x0),
    measured(b"@System@@WStrClr$qqrr17System@WideString", 21, "99a443d0f167eadbf3457b8cd67c0bc142d6a61be0b523449f34a70226a60043", Some(0), 0x0, 0x0),
    measured(b"@System@@WStrCmp$qqrv", 129, "e0975cff8405ca07eb8d1470ba3d792f2d311d44656d4b07a1c50d1fbd9e58b4", Some(0), 0x8, 0x0),
    measured(b"@System@@WStrCopy$qqrx17System@WideStringii", 73, "baa1f733552a209d36060019cf1473674d548c9937baa8ce38a227d9ae3263ca", Some(4), 0x0, 0x0),
    measured(b"@System@@WStrDelete$qqrr17System@WideStringii", 141, "fdce194faf70a5180436952307f1d41e270c43d62e30b434fb3528cff3fa2045", Some(0), 0x0, 0x0),
    measured(b"@System@@WStrFromArray$qqrr17System@WideStringpci", 23, "ae86b38258694460b4f299c2ce5ff3b56c27927a2b56612bbd6878a58d4f7b9f", None, 0x0, 0x0),
    measured(b"@System@@WStrFromChar$qqrr17System@WideStringc", 15, "aa4be221545531cb29d3492c38ef2478c50d8abac1cd63733c17726946ab94ef", Some(0), 0x0, 0x0),
    measured(b"@System@@WStrFromLStr$qqrr17System@WideStringx17System@AnsiString", 14, "7f9551912166e8fdcec19198d95ed9d1bea197225bc679e5a183a0002aa40e26", None, 0x0, 0x0),
    measured(b"@System@@WStrFromPChar$qqrr17System@WideStringpc", 44, "529c865065b401096d513d1d961c07144738843afe234ffb23cd07f887d85ad4", None, 0x0, 0x0),
    measured(b"@System@@WStrFromPCharLen$qqrr17System@WideStringpci", 131, "111350bbd4c85a7689352c558ba3eae15467da67a16b12e9fd8f025dc67c5d68", Some(0), 0x0, 0x0),
    measured(b"@System@@WStrFromPWChar$qqrr17System@WideStringpb", 56, "b69a4537e7150dc11a32081cb95ed1c4f84f2e98f0e3c0d86097774ee0ae7659", None, 0x0, 0x0),
    measured(b"@System@@WStrFromString$qqrr17System@WideStringrx28System@%SmallString$iuc$255%", 10, "0cdc1877966e621a8629b3fd554ebf9caab1e5ad1bbe3a809d52fa120d01afad", None, 0x0, 0x0),
    measured(b"@System@@WStrFromWArray$qqrr17System@WideStringpbi", 24, "d983be5c7dfe20fb95735dcc592924c1d0863c97b8982d83fb8f93d4e677096e", None, 0x0, 0x0),
    measured(b"@System@@WStrFromWChar$qqrr17System@WideStringb", 15, "ad21f629f34a68db680680a2adf845a42c30331f3b6daddf07c61aacdb9291be", Some(0), 0x0, 0x0),
    measured(b"@System@@WStrInsert$qqrx17System@WideStringr17System@WideStringi", 154, "104dc104dd1346a345d79eb201b512e62feffaabb48f1ef6f214b6d80f39b57b", Some(0), 0x0, 0x0),
    measured(b"@System@@WStrLen$qqrx17System@WideString", 10, "df11ba15518abd7fdaa8f29d05011de62241d06b545a2bc906f15f8a9433eab4", Some(0), 0xf, 0x0),
    measured(b"@System@@WStrOfWChar$qqrbi", 39, "f5ec071c042f23453c66925b3668b26067698233e5c5898459cbac35e8d44168", Some(0), 0x0, 0x0),
    measured(b"@System@@WStrPos$qqrv", 80, "ec70e641ebb5bc99fe729f050e290b6d10b964f1bc08b5d20c4f171206171b56", Some(0), 0x8, 0x0),
    measured(b"@System@@WStrSetLength$qqrr17System@WideStringi", 65, "e96b5334490d32115ac67792087c1c46a7ee79a06c591dd3581636449fae0c8f", Some(0), 0x0, 0x0),
    measured(b"@System@@WStrToPWChar$qqrx17System@WideString", 14, "703eb862706f2de017e14bc69e01cc304fa7a83590bf10f5576f8b264e8d6e9b", Some(0), 0xf, 0x0),
    measured(b"@System@@WStrToString$qqrp28System@%SmallString$iuc$255%x17System@WideStringi", 100, "ba18cbd82b87fce16e1ddd6a405f08a7617b29d524277ab70acc227ac91726dc", Some(0), 0x0, 0x0),
    measured(b"@System@@Write0Bool$qqrv", 7, "f450dc0c051e8b533c0938cfbd376c6e5614b851b065c11bd38687948febf891", None, 0x0, 0x0),
    measured(b"@System@@Write0CString$qqrv", 4, "5530763eba5e581dc5aed9cf7db367696ddefcf2ccecbe7e83c7b5bdfde8f21d", None, 0x0, 0x0),
    measured(b"@System@@Write0Char$qqrv", 82, "04c6176e7808124ae20f8a0b14e824c1c71aeb0399793158380cd5fff3f9d509", None, 0x0, 0x0),
    measured(b"@System@@Write0Ext$qqrv", 13, "53cc18a52621198d21513305ad9ffdc86d21d4b6768e64ca6cdeb2058bd70937", None, 0x0, 0x0),
    measured(b"@System@@Write0Int64$qqrv", 7, "1a9e01985137f6b1bd1b3bbdb197fd770cf15537fcd16bdb6ab54c82a0ef999c", None, 0x0, 0x0),
    measured(b"@System@@Write0LString$qqrv", 7, "c655ab345cdd7a15acd85e2751a6c8befe8742af37bc2cef61de15cef0bac67f", None, 0x0, 0x0),
    measured(b"@System@@Write0Long$qqrv", 7, "6adfd02720777405f349523bed6c818c32dfeb543981eab3436ed2480add62f9", None, 0x0, 0x0),
    measured(b"@System@@Write0Variant$qqrrpvrx14System@Variant", 8, "294589f7798a4ab8e36276fb7586a41e8e78af0b4fc6a274ecad4de4ebb81551", Some(0), 0x0, 0x0),
    measured(b"@System@@Write1Ext$qqrv", 8, "8bc75f5fe6fd00bc745c2fe9a40c757a0e9e580ef5b5d661d9a0dd4ba21ac093", None, 0x0, 0x0),
    measured(b"@System@@Write2Ext$qqrv", 49, "6e7abcaad5d048c89d4202bea37bb6660af8095746fc7291e362d34ba042398e", Some(12), 0x0, 0x0),
    measured(b"@System@@WriteBool$qqrv", 24, "90a10c5b932c8643ca9a88432d5bae7b04648d670defff700b45a2043f8744aa", None, 0x0, 0x0),
    measured(b"@System@@WriteChar$qqrv", 23, "e0595763172a37dd62a40c6c836074c75f56628274e7977a13f78796670fff11", Some(0), 0x0, 0x0),
    measured(b"@System@@WriteInt64$qqrv", 39, "b92ed2f775e245c73775ba6da805c050cd0f2a277483064d5405abd1ca0ba8c9", Some(8), 0x0, 0x0),
    measured(b"@System@@WriteLString$qqrv", 26543, "85f71e411e7ccfd59818b79082e7150b18a32549ef8cfc9db47fa3b6703f132a", Some(0), 0x0, 0x0),
    measured(b"@System@@WriteLn$qqrv", 20, "0fff629825f5f2d37ad22e76208177e14337d0a9b61f5fd2d082e0fd10c006ae", None, 0x0, 0x0),
    measured(b"@System@@WriteLong$qqrv", 38, "120b3043dc2d1a3d12e00fb86b793b0181e55db004815980adf906e31f9137e1", Some(0), 0x0, 0x0),
    measured(b"@System@@WriteRec$qqrv", 73, "1d636c1b3fac62157d8a6465c4b29e76c68d21d7122548237da5a67a83d16c7e", Some(0), 0x0, 0x0),
    measured(b"@System@@WriteVariant$qqrrpvrx14System@Varianti", 98, "26e9c1574c5f043dce0266fd236ca7618dcea106442ce12d723d86f5cf370197", Some(0), 0x0, 0x0),
    measured(b"@System@@_ArrayToPasStr$qqrv", 22, "292fd99886884a05e94f152c83ad4e207d5dc5cf2c0a13ed95e17e6e6dcc6288", None, 0x0, 0x0),
    measured(b"@System@@_CLenToPasStr$qqrv", 35, "48c1410f86e9727d7400109331a7cc3950a98727b6b8afe8e75e579a13999805", Some(0), 0xe, 0x0),
    measured(b"@System@@_CToPasStr$qqrv", 23, "98caec0e3e62e7379187a57ff2905b0047e00a73e62f3079cc8cd3902fe18203", Some(0), 0xf, 0x0),
    measured(b"@System@@_Flush$qqrrpv", 37, "c2e8de86268554f8fd0568aa8f6b41b2a9bf6d2927db76c4d10ec03dd427e59e", None, 0x0, 0x0),
    measured(b"@System@@_PasToCStr$qqrv", 18, "3b2d202a96e7eadd24ba219978caa995a100a2ef418fd2bea5c18a52a06bbb92", Some(0), 0x9, 0x0),
    measured(b"@System@@_lldiv$qqrv", 120, "c8fc00159edc8c4623652493d012cbcaf5cb62896ecdcb349d2e16c5467d178b", Some(8), 0x0, 0x0),
    measured(b"@System@@_lldivo$qqrv", 50, "16ae341cd6cb948c9ec81ed4b7bf4573b8befb4b8850c5be6cabede34533baff", None, 0x0, 0x0),
    measured(b"@System@@_llmod$qqrv", 122, "c89e5a84062c0904a4d2b2dd5b6d7da0bb860d4901f98c86159d1ad2ecec9911", Some(8), 0x0, 0x0),
    measured(b"@System@@_llmodo$qqrv", 50, "8fb7f5dfe72f27bf89d1e7a578536acb83041c2f9b9ac48862abb43b275ccdef", None, 0x0, 0x0),
    measured(b"@System@@_llmul$qqrv", 35, "2e2733b6affc54dada1436034d685cbfcacc84410a29d74606616e9fe26dd9dd", Some(8), 0xf, 0x0),
    measured(b"@System@@_llmulo$qqrv", 35, "2e2733b6affc54dada1436034d685cbfcacc84410a29d74606616e9fe26dd9dd", Some(8), 0xf, 0x0),
    measured(b"@System@@_llshl$qqrv", 28, "e93fe4ab13ef24a5a0dd0945204c1a8906a9ab6a615d4e45e921adebd5c88456", Some(0), 0xf, 0x0),
    measured(b"@System@@_lludiv$qqrv", 73, "5a57c8d292af0c133fee7d57fb1d11092da5ad87fb232c0c6370adfd0cd32582", Some(8), 0x0, 0x0),
    measured(b"@System@@_llumod$qqrv", 78, "b73fdb43a250a9ffa1e1513340f3c9451d6365623aedfa2df8411c92706a0852", Some(8), 0x0, 0x0),
    measured(b"@System@@_llushr$qqrv", 28, "65ef116bea0de09154052fb1e197075b2a7b6839e005815a467bf1fd443674be", Some(0), 0xf, 0x0),
];

const fn measured(
    name: &'static [u8],
    span: u32,
    digest: &str,
    pops: Option<u16>,
    kept: u8,
    unrestored: u8,
) -> RtlRow {
    RtlRow {
        name,
        span,
        digest: hex32(digest),
        pops,
        kept,
        unrestored,
    }
}

/// 32 bytes from 64 lowercase hexadecimal digits.
pub(super) const fn hex32(text: &str) -> [u8; 32] {
    const fn nibble(byte: u8) -> u8 {
        match byte {
            b'0'..=b'9' => byte - b'0',
            b'a'..=b'f' => byte - b'a' + 10,
            _ => panic!("digest digit"),
        }
    }
    let text = text.as_bytes();
    assert!(text.len() == 64, "digest length");
    let mut out = [0u8; 32];
    let mut at = 0;
    while at < 32 {
        out[at] = nibble(text[2 * at]) << 4 | nibble(text[2 * at + 1]);
        at += 1;
    }
    out
}

/// The row of a decorated name.
pub fn row(name: &[u8]) -> Option<&'static RtlRow> {
    ROWS.binary_search_by(|row| row.name.cmp(name))
        .ok()
        .map(|at| &ROWS[at])
}

/// SHA-256 of `bytes`.
pub fn digest(bytes: &[u8]) -> [u8; 32] {
    let mut hash = Sha256::new();
    hash.update(bytes);
    hash.finish()
}

/// Whether the routine at `rva` has the bytes the row was measured on. Reading and hashing are
/// charged as work of `budget`, one unit per byte each.
pub fn verify(
    row: &RtlRow,
    image: &PeView<'_>,
    rva: Rva,
    budget: &mut Budget,
) -> Result<bool, Error> {
    let bytes = match image.read(rva, row.span, budget) {
        Ok(bytes) => bytes,
        Err(Error::Malformed(_)) => return Ok(false),
        Err(error) => return Err(error),
    };
    budget.work(u64::from(row.span))?;
    Ok(digest(bytes) == row.digest)
}

/// Time stamp the Borland linker wrote in every image before Delphi 2006.
pub const BORLAND_STAMP: u32 = 0x2a42_5e19;

/// Exports that the Delphi 5 runtime has. The variant helpers are in System up to Delphi 5,
/// and `FreeAndNil` and `IncludeTrailingBackslash` came with Delphi 5.
pub const DELPHI5_EXPORTS: [&[u8]; 3] = [
    b"@System@@VarAdd$",
    b"@Sysutils@FreeAndNil$",
    b"@Sysutils@IncludeTrailingBackslash$",
];

/// Exports of later runtimes, which an image built by Delphi 5 lacks. Delphi 6 moved the
/// variants to their own unit and added the other two, and Delphi 2009 added the Unicode
/// string helpers.
pub const LATER_EXPORTS: [&[u8]; 4] = [
    b"@Variants@",
    b"@Sysutils@IncludeTrailingPathDelimiter$",
    b"@Sysutils@TryStrToInt$",
    b"@System@@UStrAsg$",
];

/// What an image shows of the Delphi that built it.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct VersionEvidence {
    /// The time stamp of the file header is [`BORLAND_STAMP`].
    pub borland_stamp: bool,
    /// Bits over [`DELPHI5_EXPORTS`] of the prefixes some export has.
    pub delphi5_exports: u8,
    /// Bits over [`LATER_EXPORTS`] of the prefixes some export has.
    pub later_exports: u8,
}

impl VersionEvidence {
    /// The image carries every mark of a Delphi 5 runtime. This is the condition for a row, not
    /// a proof of the version, so all the marks must be there.
    pub fn delphi5(&self) -> bool {
        self.borland_stamp
            && self.delphi5_exports == (1 << DELPHI5_EXPORTS.len()) - 1
            && self.later_exports == 0
    }
}

/// Reads the evidence of the version from the header and the exports of `image`. Work is one
/// unit per export plus one.
pub fn version_evidence(
    image: &PeView<'_>,
    exports: &[ExportFunction<'_>],
    budget: &mut Budget,
) -> Result<VersionEvidence, Error> {
    budget.work(exports.len() as u64 + 1)?;
    let data = image.data();
    let stamp = data
        .get(0x3c..0x40)
        .map(|bytes| u32::from_le_bytes(bytes.try_into().unwrap()) as usize)
        .and_then(|header| data.get(header.checked_add(8)?..header.checked_add(12)?))
        .map(|bytes| u32::from_le_bytes(bytes.try_into().unwrap()));
    let mut evidence = VersionEvidence {
        borland_stamp: stamp == Some(BORLAND_STAMP),
        ..VersionEvidence::default()
    };
    let bits = |prefixes: &[&[u8]], name: &[u8]| {
        prefixes
            .iter()
            .enumerate()
            .filter(|(_, prefix)| name.starts_with(prefix))
            .fold(0u8, |bits, (at, _)| bits | 1 << at)
    };
    for export in exports {
        evidence.delphi5_exports |= bits(&DELPHI5_EXPORTS, export.name);
        evidence.later_exports |= bits(&LATER_EXPORTS, export.name);
    }
    Ok(evidence)
}

/// Bits over `SAVED` of a register mask.
pub(crate) fn saved_bits(mask: GprMask) -> u8 {
    SAVED
        .iter()
        .enumerate()
        .filter(|&(_, &register)| mask.contains(register))
        .fold(0, |bits, (at, _)| bits | 1 << at)
}

/// A row measured from the flow of a routine, without its name.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Measured {
    pub span: u32,
    pub digest: [u8; 32],
    pub pops: Option<u16>,
    pub kept: u8,
    pub unrestored: u8,
}

/// Why a routine gives no row.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Unmeasured {
    /// Not complete, greedy, with an open path or a trap.
    Weak,
    /// An instruction lies before the start.
    OutsideSpan,
    /// A quota stopped the reading.
    Exhausted,
}

/// Measures the routine whose flow is `flow`, by the rules of this module. Used to build the
/// table from the runtime package, not by the analysis.
pub fn measure<'a>(
    budget: &mut CfgBudget<'_>,
    image: &'a PeView<'a>,
    flow: &Flow,
) -> Result<Result<Measured, Unmeasured>, CfgError> {
    let options = flow.key.options;
    if flow.status != FlowStatus::Complete
        || flow.overlap_resolution != OverlapResolution::Exact
        || claim::flow_doubt(flow).is_some()
        || flow.metrics.traps > 0
        || !options.include_exceptions
        || !options.include_jump_tables
    {
        return Ok(Err(Unmeasured::Weak));
    }
    let Some(start) = image.va_to_rva(flow.key.start) else {
        return Ok(Err(Unmeasured::OutsideSpan));
    };
    let mut end = start.0;
    for block in &flow.blocks {
        if block.start_rva < start.0 {
            return Ok(Err(Unmeasured::OutsideSpan));
        }
        end = end.max(block.start_rva + u32::from(block.len));
    }
    let facts = match read_facts(budget, image, flow)? {
        Ok(facts) => facts,
        Err(BodyRefusal::NotExact(_)) => return Ok(Err(Unmeasured::Weak)),
        Err(BodyRefusal::Exhausted(_)) => return Ok(Err(Unmeasured::Exhausted)),
    };
    let span = end - start.0;
    let Ok(bytes) = image.read(start, span, budget.parent_mut()) else {
        return Ok(Err(Unmeasured::Exhausted));
    };
    let leaf = flow.calls.is_empty()
        && facts.tails == 0
        && facts.unresolved_calls == 0
        && facts.incomplete_accesses == 0
        && flow.exception_frames.is_empty();
    Ok(Ok(Measured {
        span,
        digest: digest(bytes),
        pops: facts.pops,
        kept: if leaf {
            0x0f & !saved_bits(facts.written)
        } else {
            0
        },
        unrestored: saved_bits(facts.unrestored),
    }))
}
