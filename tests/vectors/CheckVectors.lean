/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

Runs the specification on test vectors: each line holds a label, what the reference implementation of BIP 363
answered, a message, a context, a public key and a signature. This is a test, by compiled code: no theorem
rests on it.
-/
import ShrincsProofs.Spec.Verify

open ShrincsProofs.Spec

/-- The value of a hexadecimal digit. -/
def digitValue (digit : Char) : Except String Nat :=
  if digit.isDigit then .ok (digit.toNat - '0'.toNat)
  else if 'a' ≤ digit ∧ digit ≤ 'f' then .ok (digit.toNat - 'a'.toNat + 10)
  else .error s!"not a hexadecimal digit: {digit}"

/-- The bytes a list of digits writes, two by two. -/
def bytesOfDigits : List Char → Except String (List Nat)
  | [] => .ok []
  | [_] => .error "an odd number of digits"
  | high :: low :: rest => do
    let byte := 16 * (← digitValue high) + (← digitValue low)
    return byte :: (← bytesOfDigits rest)

/-- The bytes of a field, a dash when there is none. -/
def bytesOfField (field : String) : Except String (List Nat) :=
  if field = "-" then .ok [] else bytesOfDigits field.toList

/-- Whether a verdict means accepted: `1` or `accepted`, anything else names the reason of a refusal. -/
def isAccepted (verdict : String) : Bool := verdict = "1" || verdict = "accepted"

/-- The label of a line, and whether the specification answers as the reference did. -/
def checkLine (line : String) : Except String (String × Bool) := do
  match line.splitOn " " with
  | [label, verdict, message, context, publicKey, signature] =>
    let answer := shrincsVerify (← bytesOfField message) (← bytesOfField signature) (← bytesOfField context)
      (← bytesOfField publicKey)
    return (label, answer == isAccepted verdict)
  | fields => .error s!"{fields.length} fields, not 6"

def main (arguments : List String) : IO UInt32 := do
  let mut checked := 0
  let mut different := 0
  for file in arguments do
    for line in ← IO.FS.lines file do
      if line.isEmpty || line.startsWith "#" then
        continue
      match checkLine line with
      | .ok (label, isSame) =>
        checked := checked + 1
        if !isSame then
          different := different + 1
          IO.eprintln s!"{label}: the specification does not answer as the reference"
      | .error reason => throw <| IO.userError s!"{file}: {reason}"
  IO.println s!"{checked} vectors, {different} different"
  return if different = 0 && checked > 0 then 0 else 1
