// Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
//
// Asks a 64-bit Arm processor what its instructions give, for those that ../ShrincsProofs/Spec/Instructions/Arm.lean
// defines, through the functions of `std::arch` that the crate calls. One line for each question: the function, its
// immediate, the operands from the first to the last, the answer, all in hexadecimal. The same words give the same
// questions: the seed is fixed. CheckInstructions.lean compares the answers with the definitions. This is a test, not
// a proof.
//
//   rustc -O ask_aarch64.rs && ./ask_aarch64 [<questions for each function and immediate>]

use std::arch::aarch64::*;
use std::hint::black_box;
use std::io::{self, BufWriter, Write};
use std::mem::transmute;
use std::process::ExitCode;

const SEED: u64 = 0x5348_5249_4e43_5321;
const DEFAULT_QUESTIONS: usize = 24;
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

/// Asks one question. The compiler does not know the operands: it cannot answer in the place of the processor.
macro_rules! ask {
    ($answers:ident, $function:ident $(::<$immediate:literal>)?, $($operand:expr),+) => {{
        // SAFETY: `main` has asked the processor whether it has the instructions, and each `transmute` is between two
        // types of one size for which every value is allowed.
        let answer = unsafe { $function$(::<$immediate>)?($(transmute(black_box($operand))),+) };
        let immediate = 0 $(+ $immediate)?;
        write!($answers, "{} {immediate:x}", stringify!($function))?;
        $(write!($answers, " {:x}", $operand)?;)+
        writeln!($answers, " {:x}", ask!(@bits answer, $function))?;
    }};
    (@bits $answer:ident, vaddlvq_u8) => { $answer };
    (@bits $answer:ident, vgetq_lane_u32) => { $answer };
    (@bits $answer:ident, vgetq_lane_u64) => { $answer };
    (@bits $answer:ident, vcreate_u32) => { unsafe { transmute::<_, u64>($answer) } };
    (@bits $answer:ident, vcreate_u64) => { unsafe { transmute::<_, u64>($answer) } };
    (@bits $answer:ident, $function:ident) => { unsafe { transmute::<_, u128>($answer) } };
}

/// The same question with each immediate of the list: an immediate is a constant of the program.
macro_rules! ask_each {
    ($answers:ident, $function:ident, [$($immediate:literal)*], $operands:tt) => {
        $(ask_each!(@one $answers, $function, $immediate, $operands);)*
    };
    (@one $answers:ident, $function:ident, $immediate:literal, ($($operand:expr),+)) => {
        ask!($answers, $function::<$immediate>, $($operand),+)
    };
}

fn ask_all(questions: usize, answers: &mut impl Write) -> io::Result<()> {
    let mut draws = Draws { state: SEED };
    for _ in 0..questions {
        let (a, b, c) = (draws.register(), draws.register(), draws.register());
        let (low, high) = (a as u64, b as u64);
        let word = draws.word();
        ask!(answers, vaddlvq_u8, a);
        ask!(answers, vaddq_u32, a, b);
        ask!(answers, vaddq_u8, a, b);
        ask!(answers, vandq_u8, a, b);
        ask!(answers, vbslq_u32, a, b, c);
        ask!(answers, vcombine_u32, low, high);
        ask!(answers, vcombine_u64, low, high);
        ask!(answers, vcreate_u32, low);
        ask!(answers, vcreate_u64, high);
        ask!(answers, vdupq_n_s32, word);
        ask!(answers, vdupq_n_u32, word);
        ask!(answers, vdupq_n_u8, word as u8);
        ask!(answers, veorq_u32, a, b);
        ask!(answers, vrev32q_u16, a);
        ask!(answers, vrev32q_u8, a);
        ask!(answers, vsha256h2q_u32, a, b, c);
        ask!(answers, vsha256hq_u32, a, b, c);
        ask!(answers, vsha256su0q_u32, a, b);
        ask!(answers, vsha256su1q_u32, a, b, c);
        ask!(answers, vshlq_u32, a, b);
        // Shifts near zero, both ways: a byte drawn at random is nearly always past 32.
        let small = u128::from_le_bytes(b.to_le_bytes().map(|byte| (byte % 72).wrapping_sub(36)));
        ask!(answers, vshlq_u32, a, small);
        ask!(answers, vtrn1q_u32, a, b);
        ask!(answers, vtrn1q_u64, a, b);
        ask!(answers, vtrn2q_u32, a, b);
        ask!(answers, vtrn2q_u64, a, b);
        // Every immediate that the crate uses, and the ends of the range.
        ask_each!(answers, vdupq_laneq_u32, [0 1 2 3], (a));
        ask_each!(answers, vextq_u16, [0 1 5 7], (a, b));
        ask_each!(answers, vgetq_lane_u32, [0 1 2 3], (a));
        ask_each!(answers, vgetq_lane_u64, [0 1], (a));
        ask_each!(answers, vshlq_n_u32, [0 7 10 16 19 21 26 30 31], (a));
        ask_each!(answers, vshrq_n_u32, [1 16 32], (a));
        ask_each!(answers, vshrq_n_u8, [1 4 8], (a));
        ask_each!(answers, vsliq_n_u32, [0 16 31], (a, b));
        ask_each!(answers, vsriq_n_u32, [1 2 6 11 13 16 22 25 32], (a, b));
    }
    answers.flush()
}

fn main() -> ExitCode {
    if !std::arch::is_aarch64_feature_detected!("sha2") {
        eprintln!("this processor does not have the SHA-2 instructions");
        return ExitCode::FAILURE;
    }
    let questions = match std::env::args().nth(1).map(|text| text.parse()) {
        None => DEFAULT_QUESTIONS,
        Some(Ok(questions)) => questions,
        Some(Err(refused)) => {
            eprintln!("the number of questions: {refused}");
            return ExitCode::FAILURE;
        }
    };
    match ask_all(questions, &mut BufWriter::new(io::stdout().lock())) {
        Ok(()) => ExitCode::SUCCESS,
        Err(refused) => {
            eprintln!("the answers are not written: {refused}");
            ExitCode::FAILURE
        }
    }
}
