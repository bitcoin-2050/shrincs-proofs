/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

The functions of Rust's libraries that the translation of the engines of x86-64 leaves to define, with the feature
`x86-avx2`, which turns `x86-sha-ni` on. Those of `core::arch` are the instructions of `Spec/Instructions/X86.lean` and
`Spec/Instructions/Avx2.lean`. The others are of the standard library, written from its documentation.
-/
import Aeneas
import ShrincsProofs.Rust.StandardLibrary
import ShrincsProofs.Rust.Extracted.Types

open Aeneas Aeneas.Std Result
open ShrincsProofs.Spec.Instructions

/-! ## The SHA instructions -/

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

/-! ## The AVX2 instructions -/

@[rust_fun "core::core_arch::x86::avx::_mm256_setzero_si256"]
def core.core_arch.x86.avx._mm256_setzero_si256 :
    Result core.core_arch.x86.__m256i := ok Avx2.zero

@[rust_fun "core::core_arch::x86::avx::_mm256_set_epi64x"]
def core.core_arch.x86.avx._mm256_set_epi64x (e3 e2 e1 e0 : Std.I64) :
    Result core.core_arch.x86.__m256i := ok (Avx2.setQwords e3.bv e2.bv e1.bv e0.bv)

@[rust_fun "core::core_arch::x86::avx::_mm256_setr_epi32"]
def core.core_arch.x86.avx._mm256_setr_epi32 (e0 e1 e2 e3 e4 e5 e6 e7 : Std.I32) :
    Result core.core_arch.x86.__m256i := ok (Avx2.setrDwords e0.bv e1.bv e2.bv e3.bv e4.bv e5.bv e6.bv e7.bv)

@[rust_fun "core::core_arch::x86::avx::_mm256_set1_epi8"]
def core.core_arch.x86.avx._mm256_set1_epi8 (a : Std.I8) :
    Result core.core_arch.x86.__m256i := ok (Avx2.set1Byte a.bv)

@[rust_fun "core::core_arch::x86::avx::_mm256_set1_epi16"]
def core.core_arch.x86.avx._mm256_set1_epi16 (a : Std.I16) :
    Result core.core_arch.x86.__m256i := ok (Avx2.set1Word a.bv)

@[rust_fun "core::core_arch::x86::avx::_mm256_set1_epi32"]
def core.core_arch.x86.avx._mm256_set1_epi32 (a : Std.I32) :
    Result core.core_arch.x86.__m256i := ok (Avx2.set1Dword a.bv)

@[rust_fun "core::core_arch::x86::avx2::_mm256_add_epi32"]
def core.core_arch.x86.avx2._mm256_add_epi32 (a b : core.core_arch.x86.__m256i) :
    Result core.core_arch.x86.__m256i := ok (Avx2.paddd a b)

@[rust_fun "core::core_arch::x86::avx2::_mm256_and_si256"]
def core.core_arch.x86.avx2._mm256_and_si256 (a b : core.core_arch.x86.__m256i) :
    Result core.core_arch.x86.__m256i := ok (Avx2.pand a b)

@[rust_fun "core::core_arch::x86::avx2::_mm256_andnot_si256"]
def core.core_arch.x86.avx2._mm256_andnot_si256 (a b : core.core_arch.x86.__m256i) :
    Result core.core_arch.x86.__m256i := ok (Avx2.pandn a b)

@[rust_fun "core::core_arch::x86::avx2::_mm256_cmpeq_epi32"]
def core.core_arch.x86.avx2._mm256_cmpeq_epi32 (a b : core.core_arch.x86.__m256i) :
    Result core.core_arch.x86.__m256i := ok (Avx2.pcmpeqd a b)

@[rust_fun "core::core_arch::x86::avx2::_mm256_cmpgt_epi32"]
def core.core_arch.x86.avx2._mm256_cmpgt_epi32 (a b : core.core_arch.x86.__m256i) :
    Result core.core_arch.x86.__m256i := ok (Avx2.pcmpgtd a b)

@[rust_fun "core::core_arch::x86::avx2::_mm256_madd_epi16"]
def core.core_arch.x86.avx2._mm256_madd_epi16 (a b : core.core_arch.x86.__m256i) :
    Result core.core_arch.x86.__m256i := ok (Avx2.pmaddwd a b)

@[rust_fun "core::core_arch::x86::avx2::_mm256_maddubs_epi16"]
def core.core_arch.x86.avx2._mm256_maddubs_epi16 (a b : core.core_arch.x86.__m256i) :
    Result core.core_arch.x86.__m256i := ok (Avx2.pmaddubsw a b)

@[rust_fun "core::core_arch::x86::avx2::_mm256_or_si256"]
def core.core_arch.x86.avx2._mm256_or_si256 (a b : core.core_arch.x86.__m256i) :
    Result core.core_arch.x86.__m256i := ok (Avx2.por a b)

@[rust_fun "core::core_arch::x86::avx2::_mm256_shuffle_epi8"]
def core.core_arch.x86.avx2._mm256_shuffle_epi8 (a b : core.core_arch.x86.__m256i) :
    Result core.core_arch.x86.__m256i := ok (Avx2.pshufb a b)

@[rust_fun "core::core_arch::x86::avx2::_mm256_unpackhi_epi32"]
def core.core_arch.x86.avx2._mm256_unpackhi_epi32 (a b : core.core_arch.x86.__m256i) :
    Result core.core_arch.x86.__m256i := ok (Avx2.punpckhdq a b)

@[rust_fun "core::core_arch::x86::avx2::_mm256_unpacklo_epi32"]
def core.core_arch.x86.avx2._mm256_unpacklo_epi32 (a b : core.core_arch.x86.__m256i) :
    Result core.core_arch.x86.__m256i := ok (Avx2.punpckldq a b)

@[rust_fun "core::core_arch::x86::avx2::_mm256_unpackhi_epi64"]
def core.core_arch.x86.avx2._mm256_unpackhi_epi64 (a b : core.core_arch.x86.__m256i) :
    Result core.core_arch.x86.__m256i := ok (Avx2.punpckhqdq a b)

@[rust_fun "core::core_arch::x86::avx2::_mm256_unpacklo_epi64"]
def core.core_arch.x86.avx2._mm256_unpacklo_epi64 (a b : core.core_arch.x86.__m256i) :
    Result core.core_arch.x86.__m256i := ok (Avx2.punpcklqdq a b)

@[rust_fun "core::core_arch::x86::avx2::_mm256_xor_si256"]
def core.core_arch.x86.avx2._mm256_xor_si256 (a b : core.core_arch.x86.__m256i) :
    Result core.core_arch.x86.__m256i := ok (Avx2.pxor a b)

@[rust_fun "core::core_arch::x86::avx2::_mm256_blendv_epi8"]
def core.core_arch.x86.avx2._mm256_blendv_epi8 (a b mask : core.core_arch.x86.__m256i) :
    Result core.core_arch.x86.__m256i := ok (Avx2.pblendvb a b mask)

@[rust_fun "core::core_arch::x86::avx2::_mm256_slli_epi32"]
def core.core_arch.x86.avx2._mm256_slli_epi32 (IMM8 : Std.I32) (a : core.core_arch.x86.__m256i) :
    Result core.core_arch.x86.__m256i := ok (Avx2.pslld a (immediateByte IMM8))

@[rust_fun "core::core_arch::x86::avx2::_mm256_srai_epi32"]
def core.core_arch.x86.avx2._mm256_srai_epi32 (IMM8 : Std.I32) (a : core.core_arch.x86.__m256i) :
    Result core.core_arch.x86.__m256i := ok (Avx2.psrad a (immediateByte IMM8))

@[rust_fun "core::core_arch::x86::avx2::_mm256_srli_epi32"]
def core.core_arch.x86.avx2._mm256_srli_epi32 (IMM8 : Std.I32) (a : core.core_arch.x86.__m256i) :
    Result core.core_arch.x86.__m256i := ok (Avx2.psrld a (immediateByte IMM8))

@[rust_fun "core::core_arch::x86::avx2::_mm256_movemask_epi8"]
def core.core_arch.x86.avx2._mm256_movemask_epi8 (a : core.core_arch.x86.__m256i) :
    Result Std.I32 := ok ⟨Avx2.pmovmskb a⟩

@[rust_fun "core::core_arch::x86_64::avx::_mm256_extract_epi64"]
def core.core_arch.x86_64.avx._mm256_extract_epi64 (INDEX : Std.I32) (a : core.core_arch.x86.__m256i) :
    Result Std.I64 := ok ⟨Avx2.extractQword a (immediateByte INDEX)⟩

@[rust_fun "core::core_arch::x86::{core::clone::Clone<core::core_arch::x86::__m256i>}::clone"]
def core.core_arch.x86.__m256i.Insts.CoreCloneClone.clone (self : core.core_arch.x86.__m256i) :
    Result core.core_arch.x86.__m256i := ok self

/-- It empties every register, and gives nothing: no value of the program stays in one from a function to the next. -/
@[rust_fun "core::core_arch::x86::avx::_mm256_zeroall"]
def core.core_arch.x86.avx._mm256_zeroall : Result Unit := ok ()

/-! ## The standard library -/

/-- `bool::then_some`. -/
@[rust_fun "core::bool::{bool}::then_some"]
def core.bool.Bool.then_some {T : Type _} (self : Bool) (value : T) : Result (Option T) :=
  ok (if self then some value else none)

/-- `?` on an `Option`: a value goes on, and `None` ends the function. -/
@[rust_fun
  "core::option::{core::ops::try_trait::Try<core::option::Option<@T>>}::branch"]
def core.option.Option.Insts.CoreOpsTry_traitTry.branch {T : Type _} (self : Option T) :
    Result (core.ops.control_flow.ControlFlow (Option Never) T) :=
  match self with
  | some value => ok (.Continue value)
  | none => ok (.Break none)

/-- What a function that `?` ends gives: `None`. -/
@[rust_fun
  "core::option::{core::ops::try_trait::FromResidual<core::option::Option<@T>, core::option::Option<!>>}::from_residual"]
def core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual (T : Type _) (_ : Option Never) :
    Result (Option T) := ok none

/-- `Result::ok`. -/
@[rust_fun "core::result::{core::result::Result<@T, @E>}::ok"]
def core.result.Result.ok {T : Type _} {E : Type _} (self : core.result.Result T E) : Result (Option T) :=
  match self with
  | .Ok value => .ok (some value)
  | .Err _ => .ok none

/-- `i32::trailing_zeros`. -/
@[rust_fun "core::num::{i32}::trailing_zeros"]
def core.num.I32.trailing_zeros (self : Std.I32) : Result Std.U32 := ok ⟨self.bv.ctz⟩

/-- `as_flattened`: the items of the arrays, one after the other. It panics when their count is no `usize`. -/
@[rust_fun "core::slice::{[[@T; @N]]}::as_flattened"]
def core.slice.SliceArray.as_flattened {T : Type _} {N : Std.Usize} (arrays : Slice (Array T N)) : Result (Slice T) :=
  let items := arrays.val.flatMap fun array => array.val
  if fits : items.length ≤ Usize.max then ok (.from items fits) else fail .panic

/-- `as_flattened_mut`: the same, and what is written in the items is written in the arrays, at the same place. A borrow
keeps its length: nothing else can be given back. -/
@[rust_fun "core::slice::{[[@T; @N]]}::as_flattened_mut"]
def core.slice.SliceArray.as_flattened_mut {T : Type _} {N : Std.Usize} (arrays : Slice (Array T N)) :
    Result ((Slice T) × (Slice T → Slice (Array T N))) :=
  let items := arrays.val.flatMap fun array => array.val
  let giveBack (written : Slice T) : Slice (Array T N) :=
    if written.val.length = items.length then wholeChunks N written else arrays
  if fits : items.length ≤ Usize.max then ok (.from items fits, giveBack) else fail .panic
