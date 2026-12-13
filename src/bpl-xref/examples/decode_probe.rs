//! Internal decoder probe. Not a public command.
//!
//! `adapter` measures the typed adapter from this crate. `raw` measures iced
//! directly over the same bounded windows. `--dump` prints rendered
//! instructions for a Capstone comparison in the audit scripts.

use std::env;
use std::path::Path;
use std::time::Instant;

use bpl_xref::x86::{DecodeError, Decoder, format_instruction, ir_sizes};
use bpl_xref::{Budget, ImageBytes, PeKind, PeView, Rva, Va};
use iced_x86::{Decoder as IcedDecoder, DecoderOptions, Instruction as IcedInstruction};

fn main() {
    let mut args = env::args().skip(1);
    let mode = args.next().unwrap_or_else(|| "adapter".to_owned());
    let path = args.next().unwrap_or_else(|| {
        eprintln!("usage: decode_probe adapter|raw FILE [DUMP_COUNT]");
        std::process::exit(2);
    });
    let third: Option<String> = args.next();
    let fourth: Option<String> = args.next();
    let dump_count: usize = third
        .as_deref()
        .and_then(|value| value.parse().ok())
        .unwrap_or(0);
    let path = Path::new(&path);
    let size = std::fs::metadata(path).unwrap().len();
    let mut budget = Budget::new(bpl_xref::Limits::for_inputs([size]).unwrap());
    let bytes = ImageBytes::open(path, &mut budget).unwrap();
    let image = PeView::parse(bytes.as_slice(), &mut budget).unwrap();
    assert_eq!(image.kind(), PeKind::Pe32);
    if mode == "trace" {
        let start = third
            .as_deref()
            .and_then(|value| u64::from_str_radix(value.trim_start_matches("0x"), 16).ok())
            .or_else(|| {
                image
                    .sections()
                    .iter()
                    .find(|section| section.executable && section.available_raw_bytes() > 0)
                    .map(|section| image.image_base().0 + u64::from(section.rva.0))
            })
            .expect("trace start");
        let count: usize = fourth
            .as_deref()
            .and_then(|value| value.parse().ok())
            .unwrap_or(1000);
        trace(&image, Va(start), count, &mut budget);
        return;
    }
    let mut decoder = Decoder::new(&image, &mut budget).unwrap();
    let started = Instant::now();
    let mut instructions = 0u64;
    let mut invalid = 0u64;
    let mut truncated = 0u64;
    let mut unbacked = 0u64;
    let mut bytes_seen = 0u64;
    let mut dumped = 0usize;
    for section in image.sections() {
        if !section.executable {
            continue;
        }
        let available = section.available_raw_bytes().min(section.raw_size);
        if available == 0 {
            continue;
        }
        let mut offset = 0u32;
        while offset < available {
            let va = Va(image.image_base().0 + u64::from(section.rva.0) + u64::from(offset));
            bytes_seen += 1;
            match mode.as_str() {
                "adapter" => match decoder.decode(va, &mut budget) {
                    Ok(instruction) => {
                        instructions += 1;
                        offset += u32::from(instruction.len);
                        if dumped < dump_count {
                            println!("{:08x}\t{}", va.0, format_instruction(&instruction));
                            dumped += 1;
                        }
                    }
                    Err(DecodeError::Invalid { .. }) => {
                        invalid += 1;
                        offset += 1;
                    }
                    Err(DecodeError::Truncated { .. }) => {
                        truncated += 1;
                        offset += 1;
                    }
                    Err(DecodeError::Unbacked { .. }) | Err(DecodeError::Unmapped(_)) => {
                        unbacked += 1;
                        offset += 1;
                    }
                    Err(DecodeError::NotExecutable(_)) => {
                        unbacked += 1;
                        offset += 1;
                    }
                    Err(DecodeError::UnsupportedImage { .. }) | Err(DecodeError::AddressSpace) => {
                        panic!("image rejected by decoder");
                    }
                    Err(DecodeError::Budget(error)) => panic!("budget: {error}"),
                },
                "raw" => {
                    let window = raw_window(&image, section.rva, offset, available);
                    let mut raw = IcedInstruction::default();
                    let mut iced = IcedDecoder::with_ip(32, window, va.0, DecoderOptions::NONE);
                    iced.decode_out(&mut raw);
                    match iced.last_error() {
                        iced_x86::DecoderError::None if raw.len() > 0 => {
                            instructions += 1;
                            offset += raw.len() as u32;
                        }
                        iced_x86::DecoderError::NoMoreBytes => {
                            truncated += 1;
                            offset += 1;
                        }
                        _ => {
                            invalid += 1;
                            offset += 1;
                        }
                    }
                }
                other => {
                    eprintln!("unknown mode {other}");
                    std::process::exit(2);
                }
            }
        }
    }
    let elapsed = started.elapsed();
    let sizes: Vec<String> = ir_sizes()
        .into_iter()
        .map(|(name, bytes)| format!("\"{name}\":{bytes}"))
        .collect();
    println!(
        "{{\"mode\":\"{mode}\",\"file\":\"{}\",\"instructions\":{instructions},\"bytes\":{bytes_seen},\"invalid\":{invalid},\"truncated\":{truncated},\"unbacked\":{unbacked},\"elapsed_ns\":{},\"ir\":{{{}}}}}",
        path.display(),
        elapsed.as_nanos(),
        sizes.join(",")
    );
}

fn trace(image: &PeView<'_>, start: Va, count: usize, budget: &mut Budget) {
    let mut decoder = Decoder::new(image, budget).unwrap();
    let mut va = start;
    let mut emitted = 0usize;
    while emitted < count {
        match decoder.decode(va, budget) {
            Ok(instruction) => {
                println!(
                    "{:08x}\tok\t{}\t{:?}\t{}\t{}",
                    va.0,
                    instruction.len,
                    instruction.flow,
                    instruction.op_count,
                    format_instruction(&instruction)
                );
                va = Va(va.0 + u64::from(instruction.len));
            }
            Err(DecodeError::Invalid { length, .. }) => {
                println!("{:08x}\tinvalid\t{length}\t\t0\t", va.0);
                va = Va(va.0 + 1);
            }
            Err(DecodeError::Truncated { available, .. }) => {
                println!("{:08x}\ttruncated\t{available}\t\t0\t", va.0);
                va = Va(va.0 + 1);
            }
            Err(DecodeError::Unbacked { .. }) | Err(DecodeError::Unmapped(_)) => {
                println!("{:08x}\tunbacked\t0\t\t0\t", va.0);
                va = Va(va.0 + 1);
            }
            Err(DecodeError::NotExecutable(_)) => {
                println!("{:08x}\tnot-executable\t0\t\t0\t", va.0);
                va = Va(va.0 + 1);
            }
            Err(DecodeError::UnsupportedImage { .. }) | Err(DecodeError::AddressSpace) => {
                panic!("image rejected by decoder");
            }
            Err(DecodeError::Budget(error)) => panic!("budget: {error}"),
        }
        emitted += 1;
    }
}

fn raw_window<'a>(image: &PeView<'a>, rva: Rva, offset: u32, available: u32) -> &'a [u8] {
    let section = image.section_at(Rva(rva.0 + offset)).unwrap();
    let file = section.mapped_file_offset().unwrap().0 as usize;
    let start = file + (offset as usize);
    let limit = (available - offset).min(15) as usize;
    &image.data()[start..start + limit]
}
