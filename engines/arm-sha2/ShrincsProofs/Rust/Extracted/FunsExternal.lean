/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

The functions of Rust's libraries that the translation of the engine on the SHA-2 instructions of 64-bit Arm processors
leaves to define. Those of `core::arch` are the instructions of `Spec/Instructions/Arm.lean`: which one each
function is, and which operand goes to which register, is in the table of Arm, "Arm Neon Intrinsics Reference" (IHI 0073,
version O of 15 May 2026). A `vreinterpretq` is none: the same bits, under another type. `vcreate` is a move from a
general register, and the two halves of `vcombine` are joined. The others are of the standard library, written from its
documentation.
-/
import Aeneas
import ShrincsProofs.Rust.StandardLibrary
import ShrincsProofs.Rust.Extracted.Types

open Aeneas Aeneas.Std Result
open ShrincsProofs.Spec.Instructions

/-! ## The instructions -/

/-- The immediate of an instruction: the compiler refuses a constant out of its range, which is never negative. -/
def immediate (constant : Std.I32) : Nat := constant.bv.toNat

@[rust_fun "core::core_arch::aarch64::neon::generated::vaddlvq_u8"]
def core.core_arch.aarch64.neon.generated.vaddlvq_u8
    (a : core.core_arch.arm_shared.neon.uint8x16_t) :
    Result Std.U16 := ok ⟨Arm.uaddlvBytes a⟩

@[rust_fun "core::core_arch::aarch64::neon::generated::vsliq_n_u32"]
def core.core_arch.aarch64.neon.generated.vsliq_n_u32
    (N : Std.I32) (a b : core.core_arch.arm_shared.neon.uint32x4_t) :
    Result core.core_arch.arm_shared.neon.uint32x4_t := ok (Arm.sli a b (immediate N))

@[rust_fun "core::core_arch::aarch64::neon::generated::vsriq_n_u32"]
def core.core_arch.aarch64.neon.generated.vsriq_n_u32
    (N : Std.I32) (a b : core.core_arch.arm_shared.neon.uint32x4_t) :
    Result core.core_arch.arm_shared.neon.uint32x4_t := ok (Arm.sri a b (immediate N))

@[rust_fun "core::core_arch::aarch64::neon::generated::vtrn1q_u64"]
def core.core_arch.aarch64.neon.generated.vtrn1q_u64
    (a b : core.core_arch.arm_shared.neon.uint64x2_t) :
    Result core.core_arch.arm_shared.neon.uint64x2_t := ok (Arm.trn1Doublewords a b)

@[rust_fun "core::core_arch::aarch64::neon::generated::vtrn1q_u32"]
def core.core_arch.aarch64.neon.generated.vtrn1q_u32
    (a b : core.core_arch.arm_shared.neon.uint32x4_t) :
    Result core.core_arch.arm_shared.neon.uint32x4_t := ok (Arm.trn1Words a b)

@[rust_fun "core::core_arch::aarch64::neon::generated::vtrn2q_u64"]
def core.core_arch.aarch64.neon.generated.vtrn2q_u64
    (a b : core.core_arch.arm_shared.neon.uint64x2_t) :
    Result core.core_arch.arm_shared.neon.uint64x2_t := ok (Arm.trn2Doublewords a b)

@[rust_fun "core::core_arch::aarch64::neon::generated::vtrn2q_u32"]
def core.core_arch.aarch64.neon.generated.vtrn2q_u32
    (a b : core.core_arch.arm_shared.neon.uint32x4_t) :
    Result core.core_arch.arm_shared.neon.uint32x4_t := ok (Arm.trn2Words a b)

@[rust_fun "core::core_arch::arm_shared::neon::generated::vaddq_u32"]
def core.core_arch.arm_shared.neon.generated.vaddq_u32
    (a b : core.core_arch.arm_shared.neon.uint32x4_t) :
    Result core.core_arch.arm_shared.neon.uint32x4_t := ok (Arm.addWords a b)

@[rust_fun "core::core_arch::arm_shared::neon::generated::vaddq_u8"]
def core.core_arch.arm_shared.neon.generated.vaddq_u8
    (a b : core.core_arch.arm_shared.neon.uint8x16_t) :
    Result core.core_arch.arm_shared.neon.uint8x16_t := ok (Arm.addBytes a b)

@[rust_fun "core::core_arch::arm_shared::neon::generated::vandq_u8"]
def core.core_arch.arm_shared.neon.generated.vandq_u8
    (a b : core.core_arch.arm_shared.neon.uint8x16_t) :
    Result core.core_arch.arm_shared.neon.uint8x16_t := ok (Arm.and a b)

@[rust_fun "core::core_arch::arm_shared::neon::generated::vbslq_u32"]
def core.core_arch.arm_shared.neon.generated.vbslq_u32
    (a b c : core.core_arch.arm_shared.neon.uint32x4_t) :
    Result core.core_arch.arm_shared.neon.uint32x4_t := ok (Arm.bsl a b c)

@[rust_fun "core::core_arch::arm_shared::neon::generated::vcombine_u32"]
def core.core_arch.arm_shared.neon.generated.vcombine_u32
    (a b : core.core_arch.arm_shared.neon.uint32x2_t) :
    Result core.core_arch.arm_shared.neon.uint32x4_t := ok (Arm.insUpperHalf a b)

@[rust_fun "core::core_arch::arm_shared::neon::generated::vcombine_u64"]
def core.core_arch.arm_shared.neon.generated.vcombine_u64
    (a b : core.core_arch.arm_shared.neon.uint64x1_t) :
    Result core.core_arch.arm_shared.neon.uint64x2_t := ok (Arm.insUpperHalf a b)

@[rust_fun "core::core_arch::arm_shared::neon::generated::vcreate_u32"]
def core.core_arch.arm_shared.neon.generated.vcreate_u32
    (a : Std.U64) :
    Result core.core_arch.arm_shared.neon.uint32x2_t := ok a.bv

@[rust_fun "core::core_arch::arm_shared::neon::generated::vcreate_u64"]
def core.core_arch.arm_shared.neon.generated.vcreate_u64
    (a : Std.U64) :
    Result core.core_arch.arm_shared.neon.uint64x1_t := ok a.bv

@[rust_fun "core::core_arch::arm_shared::neon::generated::vdupq_laneq_u32"]
def core.core_arch.arm_shared.neon.generated.vdupq_laneq_u32
    (N : Std.I32) (a : core.core_arch.arm_shared.neon.uint32x4_t) :
    Result core.core_arch.arm_shared.neon.uint32x4_t := ok (Arm.dupElement a (immediate N))

@[rust_fun "core::core_arch::arm_shared::neon::generated::vdupq_n_s32"]
def core.core_arch.arm_shared.neon.generated.vdupq_n_s32
    (a : Std.I32) :
    Result core.core_arch.arm_shared.neon.int32x4_t := ok (Arm.dupWord a.bv)

@[rust_fun "core::core_arch::arm_shared::neon::generated::vdupq_n_u32"]
def core.core_arch.arm_shared.neon.generated.vdupq_n_u32
    (a : Std.U32) :
    Result core.core_arch.arm_shared.neon.uint32x4_t := ok (Arm.dupWord a.bv)

@[rust_fun "core::core_arch::arm_shared::neon::generated::vdupq_n_u8"]
def core.core_arch.arm_shared.neon.generated.vdupq_n_u8
    (a : Std.U8) :
    Result core.core_arch.arm_shared.neon.uint8x16_t := ok (Arm.dupByte a.bv)

@[rust_fun "core::core_arch::arm_shared::neon::generated::veorq_u32"]
def core.core_arch.arm_shared.neon.generated.veorq_u32
    (a b : core.core_arch.arm_shared.neon.uint32x4_t) :
    Result core.core_arch.arm_shared.neon.uint32x4_t := ok (Arm.eor a b)

@[rust_fun "core::core_arch::arm_shared::neon::generated::vextq_u16"]
def core.core_arch.arm_shared.neon.generated.vextq_u16
    (N : Std.I32) (a b : core.core_arch.arm_shared.neon.uint16x8_t) :
    Result core.core_arch.arm_shared.neon.uint16x8_t := ok (Arm.ext a b (2 * immediate N))

@[rust_fun "core::core_arch::arm_shared::neon::generated::vgetq_lane_u32"]
def core.core_arch.arm_shared.neon.generated.vgetq_lane_u32
    (IMM5 : Std.I32) (a : core.core_arch.arm_shared.neon.uint32x4_t) :
    Result Std.U32 := ok ⟨Arm.umovWord a (immediate IMM5)⟩

@[rust_fun "core::core_arch::arm_shared::neon::generated::vgetq_lane_u64"]
def core.core_arch.arm_shared.neon.generated.vgetq_lane_u64
    (IMM5 : Std.I32) (a : core.core_arch.arm_shared.neon.uint64x2_t) :
    Result Std.U64 := ok ⟨Arm.umovDoubleword a (immediate IMM5)⟩

@[rust_fun "core::core_arch::arm_shared::neon::generated::vreinterpretq_u32_u8"]
def core.core_arch.arm_shared.neon.generated.vreinterpretq_u32_u8
    (a : core.core_arch.arm_shared.neon.uint8x16_t) :
    Result core.core_arch.arm_shared.neon.uint32x4_t := ok a

@[rust_fun "core::core_arch::arm_shared::neon::generated::vreinterpretq_u64_u8"]
def core.core_arch.arm_shared.neon.generated.vreinterpretq_u64_u8
    (a : core.core_arch.arm_shared.neon.uint8x16_t) :
    Result core.core_arch.arm_shared.neon.uint64x2_t := ok a

@[rust_fun "core::core_arch::arm_shared::neon::generated::vreinterpretq_u32_u16"]
def core.core_arch.arm_shared.neon.generated.vreinterpretq_u32_u16
    (a : core.core_arch.arm_shared.neon.uint16x8_t) :
    Result core.core_arch.arm_shared.neon.uint32x4_t := ok a

@[rust_fun "core::core_arch::arm_shared::neon::generated::vreinterpretq_u8_u32"]
def core.core_arch.arm_shared.neon.generated.vreinterpretq_u8_u32
    (a : core.core_arch.arm_shared.neon.uint32x4_t) :
    Result core.core_arch.arm_shared.neon.uint8x16_t := ok a

@[rust_fun "core::core_arch::arm_shared::neon::generated::vreinterpretq_u16_u32"]
def core.core_arch.arm_shared.neon.generated.vreinterpretq_u16_u32
    (a : core.core_arch.arm_shared.neon.uint32x4_t) :
    Result core.core_arch.arm_shared.neon.uint16x8_t := ok a

@[rust_fun "core::core_arch::arm_shared::neon::generated::vreinterpretq_u64_u32"]
def core.core_arch.arm_shared.neon.generated.vreinterpretq_u64_u32
    (a : core.core_arch.arm_shared.neon.uint32x4_t) :
    Result core.core_arch.arm_shared.neon.uint64x2_t := ok a

@[rust_fun "core::core_arch::arm_shared::neon::generated::vreinterpretq_u8_u64"]
def core.core_arch.arm_shared.neon.generated.vreinterpretq_u8_u64
    (a : core.core_arch.arm_shared.neon.uint64x2_t) :
    Result core.core_arch.arm_shared.neon.uint8x16_t := ok a

@[rust_fun "core::core_arch::arm_shared::neon::generated::vreinterpretq_u16_u64"]
def core.core_arch.arm_shared.neon.generated.vreinterpretq_u16_u64
    (a : core.core_arch.arm_shared.neon.uint64x2_t) :
    Result core.core_arch.arm_shared.neon.uint16x8_t := ok a

@[rust_fun "core::core_arch::arm_shared::neon::generated::vreinterpretq_u32_u64"]
def core.core_arch.arm_shared.neon.generated.vreinterpretq_u32_u64
    (a : core.core_arch.arm_shared.neon.uint64x2_t) :
    Result core.core_arch.arm_shared.neon.uint32x4_t := ok a

@[rust_fun "core::core_arch::arm_shared::neon::generated::vrev32q_u16"]
def core.core_arch.arm_shared.neon.generated.vrev32q_u16
    (a : core.core_arch.arm_shared.neon.uint16x8_t) :
    Result core.core_arch.arm_shared.neon.uint16x8_t := ok (Arm.rev32Halfwords a)

@[rust_fun "core::core_arch::arm_shared::neon::generated::vrev32q_u8"]
def core.core_arch.arm_shared.neon.generated.vrev32q_u8
    (a : core.core_arch.arm_shared.neon.uint8x16_t) :
    Result core.core_arch.arm_shared.neon.uint8x16_t := ok (Arm.rev32Bytes a)

@[rust_fun "core::core_arch::arm_shared::neon::generated::vsha256h2q_u32"]
def core.core_arch.arm_shared.neon.generated.vsha256h2q_u32
    (a b c : core.core_arch.arm_shared.neon.uint32x4_t) :
    Result core.core_arch.arm_shared.neon.uint32x4_t := ok (Arm.sha256h2 a b c)

@[rust_fun "core::core_arch::arm_shared::neon::generated::vsha256hq_u32"]
def core.core_arch.arm_shared.neon.generated.vsha256hq_u32
    (a b c : core.core_arch.arm_shared.neon.uint32x4_t) :
    Result core.core_arch.arm_shared.neon.uint32x4_t := ok (Arm.sha256h a b c)

@[rust_fun "core::core_arch::arm_shared::neon::generated::vsha256su0q_u32"]
def core.core_arch.arm_shared.neon.generated.vsha256su0q_u32
    (a b : core.core_arch.arm_shared.neon.uint32x4_t) :
    Result core.core_arch.arm_shared.neon.uint32x4_t := ok (Arm.sha256su0 a b)

@[rust_fun "core::core_arch::arm_shared::neon::generated::vsha256su1q_u32"]
def core.core_arch.arm_shared.neon.generated.vsha256su1q_u32
    (a b c : core.core_arch.arm_shared.neon.uint32x4_t) :
    Result core.core_arch.arm_shared.neon.uint32x4_t := ok (Arm.sha256su1 a b c)

@[rust_fun "core::core_arch::arm_shared::neon::generated::vshlq_n_u32"]
def core.core_arch.arm_shared.neon.generated.vshlq_n_u32
    (N : Std.I32) (a : core.core_arch.arm_shared.neon.uint32x4_t) :
    Result core.core_arch.arm_shared.neon.uint32x4_t := ok (Arm.shl a (immediate N))

@[rust_fun "core::core_arch::arm_shared::neon::generated::vshlq_u32"]
def core.core_arch.arm_shared.neon.generated.vshlq_u32
    (a : core.core_arch.arm_shared.neon.uint32x4_t) (b : core.core_arch.arm_shared.neon.int32x4_t) :
    Result core.core_arch.arm_shared.neon.uint32x4_t := ok (Arm.ushl a b)

@[rust_fun "core::core_arch::arm_shared::neon::generated::vshrq_n_u8"]
def core.core_arch.arm_shared.neon.generated.vshrq_n_u8
    (N : Std.I32) (a : core.core_arch.arm_shared.neon.uint8x16_t) :
    Result core.core_arch.arm_shared.neon.uint8x16_t := ok (Arm.ushrBytes a (immediate N))

@[rust_fun "core::core_arch::arm_shared::neon::generated::vshrq_n_u32"]
def core.core_arch.arm_shared.neon.generated.vshrq_n_u32
    (N : Std.I32) (a : core.core_arch.arm_shared.neon.uint32x4_t) :
    Result core.core_arch.arm_shared.neon.uint32x4_t := ok (Arm.ushrWords a (immediate N))

@[rust_fun "core::core_arch::arm_shared::neon::{core::clone::Clone<core::core_arch::arm_shared::neon::uint32x4_t>}::clone"]
def core.core_arch.arm_shared.neon.uint32x4_t.Insts.CoreCloneClone.clone
    (a : core.core_arch.arm_shared.neon.uint32x4_t) :
    Result core.core_arch.arm_shared.neon.uint32x4_t := ok a

/-! ## The standard library -/

/-- `bool::then_some`. -/
@[rust_fun "core::bool::{bool}::then_some"]
def core.bool.Bool.then_some {T : Type _} (self : Bool) (value : T) : Result (Option T) :=
  ok (if self then some value else none)

/-- `i32::from` on a byte, which every `i32` holds. -/
@[rust_fun "core::convert::num::{core::convert::From<i32, u8>}::from"]
def I32.Insts.CoreConvertFromU8.from (value : Std.U8) : Result Std.I32 := ok ⟨value.bv.zeroExtend 32⟩

/-- `==` on two `Option`. -/
@[rust_fun
  "core::option::{core::cmp::PartialEq<core::option::Option<@T>, core::option::Option<@T>>}::eq"]
def core.option.Option.Insts.CoreCmpPartialEqOption.eq {T : Type _} (cmpPartialEqInst : core.cmp.PartialEq T T)
    (first second : Option T) : Result Bool :=
  match first, second with
  | none, none => ok true
  | some one, some other => cmpPartialEqInst.eq one other
  | _, _ => ok false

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

/-- An index past the end of an array. -/
@[rust_fun "core::panicking::panic_bounds_check"]
def core.panicking.panic_bounds_check (_index _length : Std.Usize) : Result Never := fail .panic

/-- `Result::ok`. -/
@[rust_fun "core::result::{core::result::Result<@T, @E>}::ok"]
def core.result.Result.ok {T : Type _} {E : Type _} (self : core.result.Result T E) : Result (Option T) :=
  match self with
  | .Ok value => .ok (some value)
  | .Err _ => .ok none
