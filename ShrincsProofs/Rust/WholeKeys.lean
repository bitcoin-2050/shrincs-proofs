/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

The public key of a one-time signature that an engine computes whole, said for every state that the hashes start from: the
value to compute, apart from the instructions that compute it.
-/
import ShrincsProofs.Rust.ChainOrder
import ShrincsProofs.Rust.Tails

open ShrincsProofs.Spec ShrincsProofs.Spec.Sha256 ShrincsProofs.Rust.TweakableHashes
open ShrincsProofs.Rust.ChainOrder ShrincsProofs.Rust.Tails

namespace ShrincsProofs.Rust.WholeKeys

/-! ## One chain -/

theorem tailHash_length (start : HashWords) (tail : List Nat) : (tailHash start tail).length = 16 := by
  simp [tailHash, digestBytes, bigEndian_length]

/-- The value that a chain reaches from the index `first` after `count` steps, from a state. -/
def walkedFrom (start : HashWords) (keyAddress : List Nat) (chain first : Nat) (value : List Nat) (count : Nat) : List Nat :=
  (List.range' first count).foldl (fun value step => tailHash start (stepAddress keyAddress chain step ++ value)) value

theorem walkedFrom_next (start : HashWords) (keyAddress : List Nat) (chain first : Nat) (value : List Nat) (count : Nat) :
    walkedFrom start keyAddress chain first value (count + 1)
      = tailHash start (stepAddress keyAddress chain (first + count)
          ++ walkedFrom start keyAddress chain first value count) := by
  rw [walkedFrom, List.range'_1_concat, List.foldl_concat]
  rfl

theorem walkedFrom_length (start : HashWords) (keyAddress : List Nat) (chain first : Nat) (value : List Nat) (count : Nat)
    (value_length : value.length = 16) : (walkedFrom start keyAddress chain first value count).length = 16 := by
  cases count with
  | zero => exact value_length
  | succ count => rw [walkedFrom_next, tailHash_length]

/-- **From the state of a seed, it is the chain of the BIP.** -/
theorem walkedFrom_seeded (pkSeed keyAddress : List Nat) (seed_length : pkSeed.length = 16)
    (key_length : keyAddress.length = 22) (chain first : Nat) (value : List Nat) (value_length : value.length = 16)
    (count : Nat) :
    walkedFrom (seededState pkSeed) keyAddress chain first value count = walked pkSeed keyAddress chain first value count := by
  induction count with
  | zero => simp only [walkedFrom, walked, List.range'_zero, List.foldl_nil]
  | succ count induction_hypothesis =>
    rw [walkedFrom_next, walked_next, induction_hypothesis, tailHash_is_tweakableHash _ _ _ seed_length]
    rw [List.length_append, walked_length _ _ _ _ _ _ value_length]
    simp [stepAddress, bigEndian_length, key_length]

/-! ## Many values -/

/-- What follows a message that had 64 bytes before its last `length` ones: one bit, zeros, its length in bits. -/
def paddingAfter (length : Nat) : List Nat :=
  [0x80] ++ List.replicate ((119 - length % 64) % 64) 0 ++ bigEndian 8 (8 * (64 + length))

/-- The output of a message of any length, from the state `start` after its first 64 bytes: `rest` is what follows. -/
def messageHash (start : HashWords) (rest : List Nat) : List Nat :=
  (digestBytes (hashBlocks start (rest ++ paddingAfter rest.length))).take 16

/-- **From the state of a seed, it is a tweakable hash of the BIP.** -/
theorem messageHash_is_tweakableHash (pkSeed address input : List Nat) (seed_length : pkSeed.length = 16) :
    messageHash (seededState pkSeed) (address ++ input) = tweakableHash pkSeed address input := by
  have first_length : (pkSeed ++ zeros 48).length = 64 := by simp [zeros, seed_length]
  have padded : pad (pkSeed ++ zeros 48 ++ address ++ input)
      = (pkSeed ++ zeros 48) ++ ((address ++ input) ++ paddingAfter (address ++ input).length) := by
    rw [List.append_assoc (pkSeed ++ zeros 48), pad, paddingAfter, List.length_append, first_length,
      Nat.add_mod_left]
    simp only [List.append_assoc]
  have cut := hashBlocks_append initialHash (pkSeed ++ zeros 48)
    ((address ++ input) ++ paddingAfter (address ++ input).length) (by omega)
  rw [messageHash, tweakableHash, sha256, padded, cut, seededState]

/-! ## The public key -/

/-- The public key of a signature of `chains` values, each at its index `starts`: every chain goes to its last index, and
the values reached are hashed together. -/
def keyOfSignature (start : HashWords) (chainsAddress keyAddress : List Nat) (chains : Nat) (starts : Nat → Nat)
    (values : Nat → List Nat) : List Nat :=
  messageHash start (keyAddress ++ (List.range chains).flatMap fun chain =>
    walkedFrom start chainsAddress chain (starts chain) (values chain) (15 - starts chain))

/-- Only the indexes and the values of its chains count. -/
theorem keyOfSignature_same (start : HashWords) (chainsAddress keyAddress : List Nat) (chains : Nat)
    (starts otherStarts : Nat → Nat) (values otherValues : Nat → List Nat)
    (same_starts : ∀ chain, chain < chains → starts chain = otherStarts chain)
    (same_values : ∀ chain, chain < chains → values chain = otherValues chain) :
    keyOfSignature start chainsAddress keyAddress chains starts values
      = keyOfSignature start chainsAddress keyAddress chains otherStarts otherValues := by
  rw [keyOfSignature, keyOfSignature]
  congr 2
  apply List.flatMap_congr
  intro chain member
  have inside := List.mem_range.mp member
  rw [same_starts chain inside, same_values chain inside]

/-- **From the state of a seed, it is the hash of the chains of the BIP.** -/
theorem keyOfSignature_seeded (pkSeed chainsAddress keyAddress : List Nat) (seed_length : pkSeed.length = 16)
    (address_length : chainsAddress.length = 22) (chains : Nat) (starts : Nat → Nat) (values : Nat → List Nat)
    (values_length : ∀ chain, chain < chains → (values chain).length = 16) :
    keyOfSignature (seededState pkSeed) chainsAddress keyAddress chains starts values
      = tweakableHash pkSeed keyAddress ((List.range chains).map fun chain =>
          walked pkSeed chainsAddress chain (starts chain) (values chain) (15 - starts chain)).flatten := by
  rw [keyOfSignature, messageHash_is_tweakableHash _ _ _ seed_length, List.flatMap_def]
  congr 2
  apply List.map_congr_left
  intro chain member
  exact walkedFrom_seeded _ _ seed_length address_length _ _ _ (values_length chain (List.mem_range.mp member)) _

end ShrincsProofs.Rust.WholeKeys
