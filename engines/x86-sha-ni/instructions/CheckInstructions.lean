/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

Compares the definitions of `../ShrincsProofs/Spec/Instructions/X86.lean` with what a processor answered to
`ask_x86_64.rs`. Each line of the file holds the name of the instruction, its immediate, its operands and the answer.
This is a test, not a proof.

  lake env lean --run instructions/CheckInstructions.lean instructions/answers-x86_64.txt
-/
import ShrincsProofs.Spec.Instructions.X86

open ShrincsProofs.Spec.Instructions

def readHexadecimal (text : String) : Option Nat :=
  text.foldl (fun read digit => do
    let value ← read
    if '0' ≤ digit ∧ digit ≤ '9' then some (16 * value + (digit.toNat - '0'.toNat))
    else if 'a' ≤ digit ∧ digit ≤ 'f' then some (16 * value + (digit.toNat - 'a'.toNat + 10))
    else none) (if text.isEmpty then none else some 0)

/-- What the definition of an instruction gives, or nothing for a name or a count of operands that no instruction has. -/
def defined (name : String) (immediate : BitVec 8) (operands : List Nat) : Option Nat :=
  let register (value : Nat) : X86.Register := BitVec.ofNat 128 value
  let word (value : Nat) : BitVec 32 := BitVec.ofNat 32 value
  match name, operands with
  | "setzero", [] => some X86.zero.toNat
  | "set", [e3, e2, e1, e0] => some (X86.set (word e3) (word e2) (word e1) (word e0)).toNat
  | "paddd", [a, b] => some (X86.paddd (register a) (register b)).toNat
  | "palignr", [a, b] => some (X86.palignr (register a) (register b) immediate).toNat
  | "pshufd", [a] => some (X86.pshufd (register a) immediate).toNat
  | "pextrd", [a] => some (X86.pextrd (register a) immediate).toNat
  | "sha256msg1", [a, b] => some (X86.sha256msg1 (register a) (register b)).toNat
  | "sha256msg2", [a, b] => some (X86.sha256msg2 (register a) (register b)).toNat
  | "sha256rnds2", [a, b, k] => some (X86.sha256rnds2 (register a) (register b) (register k)).toNat
  | _, _ => none

def instructionNames : List String :=
  ["setzero", "set", "paddd", "palignr", "pshufd", "pextrd", "sha256msg1", "sha256msg2", "sha256rnds2"]

/-- The name of the instruction when the definition gives the answer of the processor. -/
def agrees (line : String) : Option String := do
  let name :: numbers := line.splitOn " " | none
  let immediate :: rest ← numbers.mapM readHexadecimal | none
  let answer ← rest.getLast?
  let given ← defined name (BitVec.ofNat 8 immediate) rest.dropLast
  if given = answer then some name else none

def main (arguments : List String) : IO UInt32 := do
  let [path] := arguments | IO.eprintln "usage: CheckInstructions.lean <file of answers>"; return 2
  let lines := (← IO.FS.lines path).toList
  let mut asked : List String := []
  for line in lines do
    match agrees line with
    | some name => unless asked.contains name do asked := name :: asked
    | none => IO.eprintln s!"the definition and the processor differ: {line}"; return 1
  for name in instructionNames do
    unless asked.contains name do IO.eprintln s!"the file asks nothing about {name}"; return 1
  IO.println s!"{lines.length} answers of the processor, the same as the definitions"
  return 0
