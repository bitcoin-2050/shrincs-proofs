/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

Compares the definitions of `../ShrincsProofs/Spec/Instructions/Avx2.lean` with what a processor answered to
`ask_avx2.rs`. Each line of the file holds the name of the function of `core::arch`, its immediate, its operands and the
answer. This is a test, not a proof.

  lake env lean --run instructions/CheckInstructions.lean instructions/answers-avx2.txt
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

/-- What the definition of a function of `core::arch` gives, or nothing for a name or a count of operands that none has.
-/
def defined (called : String) (immediate : Std.I32) (operands : List Nat) : Option Nat :=
  let register (value : Nat) : Avx2.Register := BitVec.ofNat 256 value
  let dword (value : Nat) : Std.I32 := ⟨BitVec.ofNat 32 value⟩
  let qword (value : Nat) : Std.I64 := ⟨BitVec.ofNat 64 value⟩
  let given {answer : Type} (result : Result answer) (read : answer → Nat) : Option Nat :=
    match result.match with
    | .ok value => some (read value)
    | _ => none
  match called, operands with
  | "_mm256_setzero_si256", [] =>
    given (core.core_arch.x86.avx._mm256_setzero_si256) (·.toNat)
  | "_mm256_set_epi64x", [a, b, c, d] =>
    given (core.core_arch.x86.avx._mm256_set_epi64x (qword a) (qword b) (qword c) (qword d)) (·.toNat)
  | "_mm256_setr_epi32", [e0, e1, e2, e3, e4, e5, e6, e7] =>
    given (core.core_arch.x86.avx._mm256_setr_epi32 (dword e0) (dword e1) (dword e2) (dword e3) (dword e4) (dword e5)
      (dword e6) (dword e7)) (·.toNat)
  | "_mm256_set1_epi8", [a] =>
    given (core.core_arch.x86.avx._mm256_set1_epi8 ⟨BitVec.ofNat 8 a⟩) (·.toNat)
  | "_mm256_set1_epi16", [a] =>
    given (core.core_arch.x86.avx._mm256_set1_epi16 ⟨BitVec.ofNat 16 a⟩) (·.toNat)
  | "_mm256_set1_epi32", [a] =>
    given (core.core_arch.x86.avx._mm256_set1_epi32 (dword a)) (·.toNat)
  | "_mm256_add_epi32", [a, b] =>
    given (core.core_arch.x86.avx2._mm256_add_epi32 (register a) (register b)) (·.toNat)
  | "_mm256_and_si256", [a, b] =>
    given (core.core_arch.x86.avx2._mm256_and_si256 (register a) (register b)) (·.toNat)
  | "_mm256_andnot_si256", [a, b] =>
    given (core.core_arch.x86.avx2._mm256_andnot_si256 (register a) (register b)) (·.toNat)
  | "_mm256_cmpeq_epi32", [a, b] =>
    given (core.core_arch.x86.avx2._mm256_cmpeq_epi32 (register a) (register b)) (·.toNat)
  | "_mm256_cmpgt_epi32", [a, b] =>
    given (core.core_arch.x86.avx2._mm256_cmpgt_epi32 (register a) (register b)) (·.toNat)
  | "_mm256_madd_epi16", [a, b] =>
    given (core.core_arch.x86.avx2._mm256_madd_epi16 (register a) (register b)) (·.toNat)
  | "_mm256_maddubs_epi16", [a, b] =>
    given (core.core_arch.x86.avx2._mm256_maddubs_epi16 (register a) (register b)) (·.toNat)
  | "_mm256_or_si256", [a, b] =>
    given (core.core_arch.x86.avx2._mm256_or_si256 (register a) (register b)) (·.toNat)
  | "_mm256_shuffle_epi8", [a, b] =>
    given (core.core_arch.x86.avx2._mm256_shuffle_epi8 (register a) (register b)) (·.toNat)
  | "_mm256_unpackhi_epi32", [a, b] =>
    given (core.core_arch.x86.avx2._mm256_unpackhi_epi32 (register a) (register b)) (·.toNat)
  | "_mm256_unpacklo_epi32", [a, b] =>
    given (core.core_arch.x86.avx2._mm256_unpacklo_epi32 (register a) (register b)) (·.toNat)
  | "_mm256_unpackhi_epi64", [a, b] =>
    given (core.core_arch.x86.avx2._mm256_unpackhi_epi64 (register a) (register b)) (·.toNat)
  | "_mm256_unpacklo_epi64", [a, b] =>
    given (core.core_arch.x86.avx2._mm256_unpacklo_epi64 (register a) (register b)) (·.toNat)
  | "_mm256_xor_si256", [a, b] =>
    given (core.core_arch.x86.avx2._mm256_xor_si256 (register a) (register b)) (·.toNat)
  | "_mm256_blendv_epi8", [a, b, c] =>
    given (core.core_arch.x86.avx2._mm256_blendv_epi8 (register a) (register b) (register c)) (·.toNat)
  | "_mm256_slli_epi32", [a] =>
    given (core.core_arch.x86.avx2._mm256_slli_epi32 immediate (register a)) (·.toNat)
  | "_mm256_srai_epi32", [a] =>
    given (core.core_arch.x86.avx2._mm256_srai_epi32 immediate (register a)) (·.toNat)
  | "_mm256_srli_epi32", [a] =>
    given (core.core_arch.x86.avx2._mm256_srli_epi32 immediate (register a)) (·.toNat)
  | "_mm256_movemask_epi8", [a] =>
    given (core.core_arch.x86.avx2._mm256_movemask_epi8 (register a)) (·.bv.toNat)
  | "_mm256_extract_epi64", [a] =>
    given (core.core_arch.x86_64.avx._mm256_extract_epi64 immediate (register a)) (·.bv.toNat)
  | _, _ => none

def functionNames : List String :=
  ["_mm256_setzero_si256", "_mm256_set_epi64x", "_mm256_setr_epi32", "_mm256_set1_epi8", "_mm256_set1_epi16",
   "_mm256_set1_epi32", "_mm256_add_epi32", "_mm256_and_si256", "_mm256_andnot_si256", "_mm256_cmpeq_epi32",
   "_mm256_cmpgt_epi32", "_mm256_madd_epi16", "_mm256_maddubs_epi16", "_mm256_or_si256", "_mm256_shuffle_epi8",
   "_mm256_unpackhi_epi32", "_mm256_unpacklo_epi32", "_mm256_unpackhi_epi64", "_mm256_unpacklo_epi64",
   "_mm256_xor_si256", "_mm256_blendv_epi8", "_mm256_slli_epi32", "_mm256_srai_epi32", "_mm256_srli_epi32",
   "_mm256_movemask_epi8", "_mm256_extract_epi64"]

/-- The name of the function when its definition gives the answer of the processor. -/
def agrees (line : String) : Option String := do
  let called :: numbers := line.splitOn " " | none
  let immediate :: rest ← numbers.mapM readHexadecimal | none
  let answer ← rest.getLast?
  let given ← defined called ⟨BitVec.ofNat 32 immediate⟩ rest.dropLast
  if given = answer then some called else none

def main (arguments : List String) : IO UInt32 := do
  let [path] := arguments | IO.eprintln "usage: CheckInstructions.lean <file of answers>"; return 2
  let lines := (← IO.FS.lines path).toList
  let mut asked : List String := []
  for line in lines do
    match agrees line with
    | some called => unless asked.contains called do asked := called :: asked
    | none => IO.eprintln s!"the definition and the processor differ: {line}"; return 1
  for called in functionNames do
    unless asked.contains called do IO.eprintln s!"the file asks nothing about {called}"; return 1
  IO.println s!"{lines.length} answers of the processor, the same as the definitions"
  return 0
