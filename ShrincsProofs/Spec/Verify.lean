/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

`shrincs_verify` of BIP 363 ("SHRINCS Algorithms"): what a valid signature is. The first byte of the signature
says the path; the checks come in the order of the BIP. The BIP asks for a message of at most
`2 ^ 61 - 384` bytes: this definition says nothing of a longer one.
-/
import ShrincsProofs.Spec.Stateless

namespace ShrincsProofs.Spec
open Sha256 (bigEndian)

/-- `ceildiv(min(leaf_depth, FXMSS_INDEX_BITS), 8)`: the bytes of a leaf index. -/
def leafIndexSize (leafDepth : Nat) : Nat := (min leafDepth 32 + 7) / 8

/-- The stateful path of `shrincs_verify`, once the three parts of the public key are known. -/
def verifyStateful (message signature context pkSeed slRoot sfRoot : List Nat) : Bool :=
  let leafHeight := signature.getD 0 0
  let leafDepth := fxmssHeight - leafHeight
  let indexSize := leafIndexSize leafDepth
  let leafIndex := fromBytes (slice signature 17 (17 + indexSize))
  let fxmssSignature := signature.drop (17 + indexSize)
  if signature.length < 548 ∨ 4615 < signature.length then
    false
  else if leafDepth < 32 ∧ 2 ^ leafDepth ≤ leafIndex then
    false
  else if fxmssSignature.length ≠ 514 + leafDepth * 16 then
    false
  else
    let boundMessage := bigEndian 1 0 ++ bigEndian 1 context.length ++ context ++ slRoot ++ message
    let messageDigest := statefulMessageDigest (slice signature 1 17) pkSeed sfRoot leafHeight leafIndex boundMessage
    fxmssPublicKeyFromSignature leafIndex leafHeight fxmssSignature messageDigest pkSeed == some sfRoot

/-- `shrincs_verify`. -/
def shrincsVerify (message signature context publicKey : List Nat) : Bool :=
  if 255 < context.length then
    false
  else if publicKey.length ≠ 48 then
    false
  else
    let pkSeed := slice publicKey 0 16
    let slRoot := slice publicKey 16 32
    let sfRoot := slice publicKey 32 48
    match signature with
    | [] => false
    | indicator :: rest =>
      if indicator = fxmssHeight then
        slhDsaVerify (sfRoot ++ message) rest context pkSeed slRoot
      else
        verifyStateful message signature context pkSeed slRoot sfRoot

end ShrincsProofs.Spec
