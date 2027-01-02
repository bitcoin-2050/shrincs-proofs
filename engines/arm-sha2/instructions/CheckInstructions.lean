/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

Compares the definitions of `../ShrincsProofs/Spec/Instructions/Arm.lean` with what a processor answered to
`ask_aarch64.rs`. Each line of the file holds the name of the instruction, its immediate, its operands and the answer.
This is a test, not a proof.

  lake env lean --run instructions/CheckInstructions.lean instructions/answers-aarch64.txt
-/
import ShrincsProofs.Rust.Extracted.FunsExternal

open Aeneas Aeneas.Std Result
open ShrincsProofs.Spec.Instructions

def readHexadecimal (text : String) : Option Nat :=
  text.foldl (fun read digit => do
    let value ← read
    if '0' ≤ digit ∧ digit ≤ '9' then some (16 * value + (digit.toNat - '0'.toNat))
    else if 'a' ≤ digit ∧ digit ≤ 'f' then some (16 * value + (digit.toNat - 'a'.toNat + 10))
    else none) (if text.isEmpty then none else some 0)

/-- What the definition of a function of `core::arch` gives, or nothing for a name or a count of operands that none has. -/
def defined (called : String) (immediate : Std.I32) (operands : List Nat) : Option Nat :=
  let register (value : Nat) : Arm.Register := BitVec.ofNat 128 value
  let half (value : Nat) : Arm.HalfRegister := BitVec.ofNat 64 value
  let given {answer : Type} (result : Result answer) (read : answer → Nat) : Option Nat :=
    match result.match with
    | .ok value => some (read value)
    | _ => none
  match called, operands with
  | "vaddlvq_u8", [a] =>
    given (core.core_arch.aarch64.neon.generated.vaddlvq_u8 (register a)) (·.bv.toNat)
  | "vsliq_n_u32", [a, b] =>
    given (core.core_arch.aarch64.neon.generated.vsliq_n_u32 immediate (register a) (register b)) (·.toNat)
  | "vsriq_n_u32", [a, b] =>
    given (core.core_arch.aarch64.neon.generated.vsriq_n_u32 immediate (register a) (register b)) (·.toNat)
  | "vtrn1q_u64", [a, b] =>
    given (core.core_arch.aarch64.neon.generated.vtrn1q_u64 (register a) (register b)) (·.toNat)
  | "vtrn1q_u32", [a, b] =>
    given (core.core_arch.aarch64.neon.generated.vtrn1q_u32 (register a) (register b)) (·.toNat)
  | "vtrn2q_u64", [a, b] =>
    given (core.core_arch.aarch64.neon.generated.vtrn2q_u64 (register a) (register b)) (·.toNat)
  | "vtrn2q_u32", [a, b] =>
    given (core.core_arch.aarch64.neon.generated.vtrn2q_u32 (register a) (register b)) (·.toNat)
  | "vaddq_u32", [a, b] =>
    given (core.core_arch.arm_shared.neon.generated.vaddq_u32 (register a) (register b)) (·.toNat)
  | "vaddq_u8", [a, b] =>
    given (core.core_arch.arm_shared.neon.generated.vaddq_u8 (register a) (register b)) (·.toNat)
  | "vandq_u8", [a, b] =>
    given (core.core_arch.arm_shared.neon.generated.vandq_u8 (register a) (register b)) (·.toNat)
  | "vbslq_u32", [a, b, c] =>
    given (core.core_arch.arm_shared.neon.generated.vbslq_u32 (register a) (register b) (register c)) (·.toNat)
  | "vcombine_u32", [a, b] =>
    given (core.core_arch.arm_shared.neon.generated.vcombine_u32 (half a) (half b)) (·.toNat)
  | "vcombine_u64", [a, b] =>
    given (core.core_arch.arm_shared.neon.generated.vcombine_u64 (half a) (half b)) (·.toNat)
  | "vcreate_u32", [a] =>
    given (core.core_arch.arm_shared.neon.generated.vcreate_u32 ⟨half a⟩) (·.toNat)
  | "vcreate_u64", [a] =>
    given (core.core_arch.arm_shared.neon.generated.vcreate_u64 ⟨half a⟩) (·.toNat)
  | "vdupq_laneq_u32", [a] =>
    given (core.core_arch.arm_shared.neon.generated.vdupq_laneq_u32 immediate (register a)) (·.toNat)
  | "vdupq_n_s32", [a] =>
    given (core.core_arch.arm_shared.neon.generated.vdupq_n_s32 ⟨BitVec.ofNat 32 a⟩) (·.toNat)
  | "vdupq_n_u32", [a] =>
    given (core.core_arch.arm_shared.neon.generated.vdupq_n_u32 ⟨BitVec.ofNat 32 a⟩) (·.toNat)
  | "vdupq_n_u8", [a] =>
    given (core.core_arch.arm_shared.neon.generated.vdupq_n_u8 ⟨BitVec.ofNat 8 a⟩) (·.toNat)
  | "veorq_u32", [a, b] =>
    given (core.core_arch.arm_shared.neon.generated.veorq_u32 (register a) (register b)) (·.toNat)
  | "vextq_u16", [a, b] =>
    given (core.core_arch.arm_shared.neon.generated.vextq_u16 immediate (register a) (register b)) (·.toNat)
  | "vgetq_lane_u32", [a] =>
    given (core.core_arch.arm_shared.neon.generated.vgetq_lane_u32 immediate (register a)) (·.bv.toNat)
  | "vgetq_lane_u64", [a] =>
    given (core.core_arch.arm_shared.neon.generated.vgetq_lane_u64 immediate (register a)) (·.bv.toNat)
  | "vrev32q_u16", [a] =>
    given (core.core_arch.arm_shared.neon.generated.vrev32q_u16 (register a)) (·.toNat)
  | "vrev32q_u8", [a] =>
    given (core.core_arch.arm_shared.neon.generated.vrev32q_u8 (register a)) (·.toNat)
  | "vsha256h2q_u32", [a, b, c] =>
    given (core.core_arch.arm_shared.neon.generated.vsha256h2q_u32 (register a) (register b) (register c)) (·.toNat)
  | "vsha256hq_u32", [a, b, c] =>
    given (core.core_arch.arm_shared.neon.generated.vsha256hq_u32 (register a) (register b) (register c)) (·.toNat)
  | "vsha256su0q_u32", [a, b] =>
    given (core.core_arch.arm_shared.neon.generated.vsha256su0q_u32 (register a) (register b)) (·.toNat)
  | "vsha256su1q_u32", [a, b, c] =>
    given (core.core_arch.arm_shared.neon.generated.vsha256su1q_u32 (register a) (register b) (register c)) (·.toNat)
  | "vshlq_n_u32", [a] =>
    given (core.core_arch.arm_shared.neon.generated.vshlq_n_u32 immediate (register a)) (·.toNat)
  | "vshlq_u32", [a, b] =>
    given (core.core_arch.arm_shared.neon.generated.vshlq_u32 (register a) (register b)) (·.toNat)
  | "vshrq_n_u8", [a] =>
    given (core.core_arch.arm_shared.neon.generated.vshrq_n_u8 immediate (register a)) (·.toNat)
  | "vshrq_n_u32", [a] =>
    given (core.core_arch.arm_shared.neon.generated.vshrq_n_u32 immediate (register a)) (·.toNat)
  | _, _ => none

def instructionNames : List String := ["vaddlvq_u8", "vsliq_n_u32", "vsriq_n_u32", "vtrn1q_u64", "vtrn1q_u32", "vtrn2q_u64", "vtrn2q_u32", "vaddq_u32", "vaddq_u8", "vandq_u8", "vbslq_u32", "vcombine_u32", "vcombine_u64", "vcreate_u32", "vcreate_u64", "vdupq_laneq_u32", "vdupq_n_s32", "vdupq_n_u32", "vdupq_n_u8", "veorq_u32", "vextq_u16", "vgetq_lane_u32", "vgetq_lane_u64", "vrev32q_u16", "vrev32q_u8", "vsha256h2q_u32", "vsha256hq_u32", "vsha256su0q_u32", "vsha256su1q_u32", "vshlq_n_u32", "vshlq_u32", "vshrq_n_u8", "vshrq_n_u32"]

/-- The name of the instruction when the definition gives the answer of the processor. -/
def agrees (line : String) : Option String := do
  let called :: numbers := line.splitOn " " | none
  let immediate :: rest ← numbers.mapM readHexadecimal | none
  let answer ← rest.getLast?
  let given ← defined called (⟨BitVec.ofNat 32 immediate⟩) rest.dropLast
  if given = answer then some called else none

def main (arguments : List String) : IO UInt32 := do
  let [path] := arguments | IO.eprintln "usage: CheckInstructions.lean <file of answers>"; return 2
  let lines := (← IO.FS.lines path).toList
  let mut asked : List String := []
  for line in lines do
    match agrees line with
    | some called => unless asked.contains called do asked := called :: asked
    | none => IO.eprintln s!"the definition and the processor differ: {line}"; return 1
  for called in instructionNames do
    unless asked.contains called do IO.eprintln s!"the file asks nothing about {called}"; return 1
  IO.println s!"{lines.length} answers of the processor, the same as the definitions"
  return 0
