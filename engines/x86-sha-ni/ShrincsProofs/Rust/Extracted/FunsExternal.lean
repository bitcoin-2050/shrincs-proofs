/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

The functions of Rust's libraries that the translation of the engine on the SHA instructions of x86-64 leaves to
define. The nine of `core::arch` are the instructions of `Spec/Instructions/X86.lean`. The six others are of the
standard library: `Rust/StandardLibrary.lean` has them.
-/
import Aeneas
import ShrincsProofs.Rust.StandardLibrary
import ShrincsProofs.Rust.Extracted.Types

open Aeneas Aeneas.Std Result
open ShrincsProofs.Spec.Instructions

/-! ## The instructions -/

/-- The immediate of an instruction: the compiler refuses a constant that does not hold in its bits. -/
def immediateByte (constant : Std.I32) : BitVec 8 := constant.bv.setWidth 8

@[rust_fun "core::core_arch::x86::{core::clone::Clone<core::core_arch::x86::__m128i>}::clone"]
def core.core_arch.x86.__m128i.Insts.CoreCloneClone.clone (self : core.core_arch.x86.__m128i) :
    Result core.core_arch.x86.__m128i := ok self

@[rust_fun "core::core_arch::x86::sha::_mm_sha256msg1_epu32"]
def core.core_arch.x86.sha._mm_sha256msg1_epu32 (a b : core.core_arch.x86.__m128i) :
    Result core.core_arch.x86.__m128i := ok (X86.sha256msg1 a b)

@[rust_fun "core::core_arch::x86::sha::_mm_sha256msg2_epu32"]
def core.core_arch.x86.sha._mm_sha256msg2_epu32 (a b : core.core_arch.x86.__m128i) :
    Result core.core_arch.x86.__m128i := ok (X86.sha256msg2 a b)

@[rust_fun "core::core_arch::x86::sha::_mm_sha256rnds2_epu32"]
def core.core_arch.x86.sha._mm_sha256rnds2_epu32 (a b k : core.core_arch.x86.__m128i) :
    Result core.core_arch.x86.__m128i := ok (X86.sha256rnds2 a b k)

@[rust_fun "core::core_arch::x86::sse2::_mm_add_epi32"]
def core.core_arch.x86.sse2._mm_add_epi32 (a b : core.core_arch.x86.__m128i) :
    Result core.core_arch.x86.__m128i := ok (X86.paddd a b)

@[rust_fun "core::core_arch::x86::sse2::_mm_set_epi32"]
def core.core_arch.x86.sse2._mm_set_epi32 (e3 e2 e1 e0 : Std.I32) :
    Result core.core_arch.x86.__m128i := ok (X86.set e3.bv e2.bv e1.bv e0.bv)

@[rust_fun "core::core_arch::x86::sse2::_mm_setzero_si128"]
def core.core_arch.x86.sse2._mm_setzero_si128 : Result core.core_arch.x86.__m128i := ok X86.zero

@[rust_fun "core::core_arch::x86::sse2::_mm_shuffle_epi32"]
def core.core_arch.x86.sse2._mm_shuffle_epi32 (IMM8 : Std.I32) (a : core.core_arch.x86.__m128i) :
    Result core.core_arch.x86.__m128i := ok (X86.pshufd a (immediateByte IMM8))

@[rust_fun "core::core_arch::x86::sse41::_mm_extract_epi32"]
def core.core_arch.x86.sse41._mm_extract_epi32 (IMM8 : Std.I32) (a : core.core_arch.x86.__m128i) :
    Result Std.I32 := ok ⟨X86.pextrd a (immediateByte IMM8)⟩

@[rust_fun "core::core_arch::x86::ssse3::_mm_alignr_epi8"]
def core.core_arch.x86.ssse3._mm_alignr_epi8 (IMM8 : Std.I32) (a b : core.core_arch.x86.__m128i) :
    Result core.core_arch.x86.__m128i := ok (X86.palignr a b (immediateByte IMM8))
