// Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
//
// Asks an x86-64 processor what its instructions give, for the nine that ../ShrincsProofs/Spec/Instructions/X86.lean
// defines. One line for each question: the name, the immediate, the operands from the first to the last, the answer, all
// in hexadecimal. The same words give the same questions: the seed is fixed. CheckInstructions.lean compares the answers
// with the definitions. This is a test, not a proof.
//
//   rustc -O ask_x86_64.rs && ./ask_x86_64 [<questions for each instruction and immediate>]

use std::arch::x86_64::{
    __m128i, _mm_add_epi32, _mm_alignr_epi8, _mm_extract_epi32, _mm_set_epi32, _mm_setzero_si128,
    _mm_sha256msg1_epu32, _mm_sha256msg2_epu32, _mm_sha256rnds2_epu32, _mm_shuffle_epi32,
};
use std::hint::black_box;
use std::io::{self, BufWriter, Write};
use std::mem::transmute;
use std::process::ExitCode;

const SEED: u64 = 0x5348_5249_4e43_5321;
const DEFAULT_QUESTIONS: usize = 32;
/// Words whose sums and shifts reach both ends: one word in four is one of them.
const EDGE_WORDS: [u32; 4] = [0, 1, 0x8000_0000, 0xffff_ffff];

/// SplitMix64, by Sebastiano Vigna: short, and the same everywhere.
struct Draws {
    state: u64,
}

impl Draws {
    fn next(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut mixed = self.state;
        mixed = (mixed ^ (mixed >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        mixed = (mixed ^ (mixed >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        mixed ^ (mixed >> 31)
    }

    fn word(&mut self) -> u32 {
        let drawn = self.next();
        if drawn >> 62 == 0 {
            return EDGE_WORDS[(drawn & 3) as usize];
        }
        drawn as u32
    }

    fn register(&mut self) -> u128 {
        (0..4).fold(0, |register, _| (register << 32) | u128::from(self.word()))
    }
}

/// What a register holds, bit 0 first: no instruction that is asked about takes part in it.
fn bits(register: __m128i) -> u128 {
    // SAFETY: both types are 16 bytes for which every value is allowed.
    unsafe { transmute(register) }
}

/// A register that holds these bits. The compiler does not know them: it cannot answer in the place of the processor.
fn register(bits: u128) -> __m128i {
    // SAFETY: both types are 16 bytes for which every value is allowed.
    unsafe { transmute(black_box(bits)) }
}

/// Asks one question for each immediate of the list: an immediate is a constant of the program.
macro_rules! for_each_immediate {
    ($answers:ident, $name:literal, $operands:expr, [$($immediate:literal)*], $instruction:ident $arguments:tt, $read:expr) => {
        $(
            // SAFETY: `main` has asked the processor whether it has the instructions.
            let answer = unsafe { $instruction::<$immediate> $arguments };
            writeln!($answers, "{} {:x} {} {:x}", $name, $immediate, $operands, $read(answer))?;
        )*
    };
}

fn ask(questions: usize, answers: &mut impl Write) -> io::Result<()> {
    let mut draws = Draws { state: SEED };
    // SAFETY: here and below, `main` has asked the processor whether it has the instructions.
    writeln!(
        answers,
        "setzero 0 {:x}",
        bits(unsafe { _mm_setzero_si128() })
    )?;
    for _ in 0..questions {
        let (first, second, third) = (draws.register(), draws.register(), draws.register());
        let two = format!("{first:x} {second:x}");
        let sum = unsafe { _mm_add_epi32(register(first), register(second)) };
        writeln!(answers, "paddd 0 {two} {:x}", bits(sum))?;
        let message_one = unsafe { _mm_sha256msg1_epu32(register(first), register(second)) };
        writeln!(answers, "sha256msg1 0 {two} {:x}", bits(message_one))?;
        let message_two = unsafe { _mm_sha256msg2_epu32(register(first), register(second)) };
        writeln!(answers, "sha256msg2 0 {two} {:x}", bits(message_two))?;
        let rounds =
            unsafe { _mm_sha256rnds2_epu32(register(first), register(second), register(third)) };
        writeln!(answers, "sha256rnds2 0 {two} {third:x} {:x}", bits(rounds))?;
        let words = [draws.word(), draws.word(), draws.word(), draws.word()];
        let [highest, third_word, second_word, lowest] = black_box(words).map(u32::cast_signed);
        let set = unsafe { _mm_set_epi32(highest, third_word, second_word, lowest) };
        writeln!(
            answers,
            "set 0 {:x} {:x} {:x} {:x} {:x}",
            words[0],
            words[1],
            words[2],
            words[3],
            bits(set)
        )?;
        for_each_immediate!(answers, "palignr", two, [0 1 4 8 12 15 16 17 24 31 32 255],
            _mm_alignr_epi8(register(first), register(second)), bits);
        let one = format!("{first:x}");
        for_each_immediate!(answers, "pshufd", one, [0x00 0x0e 0x1b 0x39 0x4e 0x93 0xb1 0xe4 0xff],
            _mm_shuffle_epi32(register(first)), bits);
        for_each_immediate!(answers, "pextrd", one, [0 1 2 3], _mm_extract_epi32(register(first)), i32::cast_unsigned);
    }
    answers.flush()
}

fn main() -> ExitCode {
    let has_instructions = is_x86_feature_detected!("sha")
        && is_x86_feature_detected!("sse4.1")
        && is_x86_feature_detected!("ssse3");
    if !has_instructions {
        eprintln!("this processor has no SHA instructions: nothing to ask");
        return ExitCode::FAILURE;
    }
    let questions = match std::env::args().nth(1).map(|count| count.parse()) {
        None => DEFAULT_QUESTIONS,
        Some(Ok(count)) => count,
        Some(Err(reason)) => {
            eprintln!("the number of questions: {reason}");
            return ExitCode::FAILURE;
        }
    };
    match ask(questions, &mut BufWriter::new(io::stdout().lock())) {
        Ok(()) => ExitCode::SUCCESS,
        Err(reason) => {
            eprintln!("the answers could not be written: {reason}");
            ExitCode::FAILURE
        }
    }
}
