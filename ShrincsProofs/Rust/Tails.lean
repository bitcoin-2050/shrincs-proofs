/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

The hashes of one block after the seed of a key, said on the bytes of the message: what an engine that writes these
blocks by itself has to give, whatever its instructions.
-/
import ShrincsProofs.Rust.Bytes
import ShrincsProofs.Rust.TweakableHashes

open ShrincsProofs.Spec ShrincsProofs.Spec.Sha256 ShrincsProofs.Rust.TweakableHashes
open ShrincsProofs.Rust.Bytes

namespace ShrincsProofs.Rust.Tails

/-- The output of the last block of a message, from the state `start` after its first one: `tail` is what the message has
after these 64 bytes. -/
def tailHash (start : HashWords) (tail : List Nat) : List Nat :=
  (digestBytes (compress start (blockWords (paddedTail tail)))).take 16

/-- The state after the seed of a key and its zeros. -/
def seededState (pkSeed : List Nat) : HashWords := hashBlocks initialHash (pkSeed ++ zeros 48)

/-- **One last block after the seed is a tweakable hash of the BIP.** -/
theorem tailHash_is_tweakableHash (pkSeed address input : List Nat) (seed_length : pkSeed.length = 16)
    (short : (address ++ input).length ≤ 55) :
    tailHash (seededState pkSeed) (address ++ input) = tweakableHash pkSeed address input := by
  refine (blockHash_of_tail pkSeed _ seed_length short).trans ?_
  rw [tweakableHash, List.append_assoc (pkSeed ++ zeros 48)]

/-- **The block of a pair**: the address, the left value, the right value, the padding. -/
theorem pair_block (first ends left right : List Nat) (first_length : first.length = 16) (ends_length : ends.length = 6)
    (left_length : left.length = 16) (right_length : right.length = 16) :
    paddedTail (first ++ ends ++ (left ++ right)) = first ++ ((ends ++ left.take 10) ++ ((left.drop 10 ++ right.take 10)
      ++ ((right.drop 10 ++ 0x80 :: List.replicate 5 0) ++ bigEndian 4 (8 * (64 + 54))))) := by
  have total : (first ++ ends ++ (left ++ right)).length = 54 := by simp [first_length, ends_length, left_length, right_length]
  have cut (value : List Nat) (rest : List Nat) : value.take 10 ++ (value.drop 10 ++ rest) = value ++ rest := by
    rw [← List.append_assoc, List.take_append_drop]
  rw [paddedTail, total, bigEndian_eight _ (by decide)]
  simp only [List.append_assoc, cut]
  rfl

/-- **The block of one value**: the address, the value, the padding. -/
theorem value_block (first ends value : List Nat) (first_length : first.length = 16) (ends_length : ends.length = 6)
    (value_length : value.length = 16) :
    paddedTail (first ++ ends ++ value) = first ++ ((ends ++ value.take 10) ++ ((value.drop 10 ++ 0x80 :: List.replicate 9 0)
      ++ (List.replicate 12 0 ++ bigEndian 4 (8 * (64 + 38))))) := by
  have total : (first ++ ends ++ value).length = 38 := by simp [first_length, ends_length, value_length]
  have cut (rest : List Nat) : value.take 10 ++ (value.drop 10 ++ rest) = value ++ rest := by
    rw [← List.append_assoc, List.take_append_drop]
  rw [paddedTail, total, bigEndian_eight _ (by decide)]
  simp only [List.append_assoc, cut]
  rfl

end ShrincsProofs.Rust.Tails
