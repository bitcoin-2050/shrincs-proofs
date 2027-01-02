// Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
//
// Asks an x86-64 processor what its AVX2 instructions give, for the functions of `core::arch` that
// ../ShrincsProofs/Spec/Instructions/Avx2.lean defines. One line for each question: the name, the immediate, the
// operands from the first to the last, the answer, all in hexadecimal. The same words give the same questions: the seed
// is fixed. CheckInstructions.lean compares the answers with the definitions. This is a test, not a proof.
//
//   rustc -O ask_avx2.rs && ./ask_avx2 [<questions for each function and immediate>]

use std::arch::x86_64::*;
use std::hint::black_box;
use std::io::{self, BufWriter, Write};
use std::mem::transmute;
use std::process::ExitCode;

const SEED: u64 = 0x5348_5249_4e43_5332;
const DEFAULT_QUESTIONS: usize = 32;
/// Words whose sums, comparisons and shifts reach both ends: one word in four is one of them.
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

    fn words(&mut self) -> [u32; 8] {
        std::array::from_fn(|_| self.word())
    }

    /// Words that are those of `others` at one place in two: two drawn words are almost never equal.
    fn words_near(&mut self, others: [u32; 8]) -> [u32; 8] {
        others.map(|other| {
            if self.next() >> 63 == 0 {
                other
            } else {
                self.word()
            }
        })
    }
}

/// What is written and read, in hexadecimal. No instruction that is asked about takes part in it.
trait Hexadecimal {
    fn hexadecimal(self) -> String;
}

impl Hexadecimal for __m256i {
    fn hexadecimal(self) -> String {
        // SAFETY: both types are 32 bytes for which every value is allowed.
        let words: [u32; 8] = unsafe { transmute(self) };
        words
            .iter()
            .rev()
            .map(|word| format!("{word:08x}"))
            .collect()
    }
}

macro_rules! hexadecimal_integers {
    ($($integer:ty)*) => {
        $(impl Hexadecimal for $integer {
            fn hexadecimal(self) -> String {
                format!("{self:x}")
            }
        })*
    };
}
hexadecimal_integers!(i8 i16 i32 i64);

/// A register that holds these words, the lowest first.
fn register(words: [u32; 8]) -> __m256i {
    // SAFETY: both types are 32 bytes for which every value is allowed.
    unsafe { transmute(words) }
}

/// Asks one question. The compiler does not know the operands: it cannot answer in the place of the processor.
macro_rules! ask {
    ($answers:ident, $function:ident $(::<$immediate:literal>)?, $($operand:expr),*) => {{
        // SAFETY: `main` has asked the processor whether it has the instructions.
        let answer = unsafe { $function $(::<$immediate>)? ($(black_box($operand)),*) };
        let immediate: &[i32] = &[$($immediate)?];
        write!($answers, "{} {:x}", stringify!($function), immediate.first().unwrap_or(&0))?;
        $(write!($answers, " {}", $operand.hexadecimal())?;)*
        writeln!($answers, " {}", answer.hexadecimal())?;
    }};
}

/// Asks one question for each immediate of the list: an immediate is a constant of the program.
macro_rules! ask_each {
    ($answers:ident, $function:ident, [$($immediate:literal)*], $operand:expr) => {
        $(ask!($answers, $function::<$immediate>, $operand);)*
    };
}

/// Asks the same question of each function of the list.
macro_rules! ask_all_of {
    ($answers:ident, [$($function:ident)*], $first:expr, $second:expr) => {
        $(ask!($answers, $function, $first, $second);)*
    };
}

fn ask_all(questions: usize, answers: &mut impl Write) -> io::Result<()> {
    let mut draws = Draws { state: SEED };
    ask!(answers, _mm256_setzero_si256,);
    for _ in 0..questions {
        let first_words = draws.words();
        let first = register(first_words);
        let second = register(draws.words());
        let mask = register(draws.words());
        let near = register(draws.words_near(first_words));
        ask_all_of!(answers, [_mm256_add_epi32 _mm256_and_si256 _mm256_andnot_si256 _mm256_madd_epi16
            _mm256_maddubs_epi16 _mm256_or_si256 _mm256_shuffle_epi8 _mm256_unpackhi_epi32 _mm256_unpacklo_epi32
            _mm256_unpackhi_epi64 _mm256_unpacklo_epi64 _mm256_xor_si256], first, second);
        ask_all_of!(answers, [_mm256_cmpeq_epi32 _mm256_cmpgt_epi32], first, near);
        ask!(answers, _mm256_blendv_epi8, first, second, mask);
        ask_each!(answers, _mm256_slli_epi32, [0 1 7 16 31 32 255], first);
        ask_each!(answers, _mm256_srai_epi32, [0 1 7 16 31 32 255], first);
        ask_each!(answers, _mm256_srli_epi32, [0 1 7 16 31 32 255], first);
        ask_each!(answers, _mm256_extract_epi64, [0 1 2 3], first);
        ask!(answers, _mm256_movemask_epi8, first);
        let [e0, e1, e2, e3, e4, e5, e6, e7] = draws.words().map(u32::cast_signed);
        ask!(answers, _mm256_setr_epi32, e0, e1, e2, e3, e4, e5, e6, e7);
        ask!(answers, _mm256_set1_epi32, e0);
        ask!(answers, _mm256_set1_epi16, e1 as i16);
        ask!(answers, _mm256_set1_epi8, e2 as i8);
        let [q3, q2, q1, q0]: [i64; 4] = std::array::from_fn(|_| draws.next().cast_signed());
        ask!(answers, _mm256_set_epi64x, q3, q2, q1, q0);
    }
    answers.flush()
}

fn main() -> ExitCode {
    if !is_x86_feature_detected!("avx2") {
        eprintln!("this processor has no AVX2 instructions: nothing to ask");
        return ExitCode::FAILURE;
    }
    let questions = match std::env::args().nth(1).map(|count| count.parse()) {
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
            eprintln!("the answers could not be written: {refused}");
            ExitCode::FAILURE
        }
    }
}
