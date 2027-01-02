/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

Many blocks from the state of a key, for any count of blocks: `hash_blocks` of `src/tweakable.rs`, as Aeneas translated it.
-/
import ShrincsProofs.Rust.TweakableHashes

open Aeneas Aeneas.Std Result
open ShrincsProofs.Spec ShrincsProofs.Spec.Sha256 ShrincsProofs.Rust.Copies

namespace ShrincsProofs.Rust.TweakableHashes

open bitcoin2050_shrincs

/-- **`hash_blocks` hashes each block from the state of the key**, into the output at its place. -/
theorem hash_blocks_spec (hashes : tweakable.TweakableHash) (blocks : Slice (Array Std.U8 64#usize))
    (outputs : Slice (Array Std.U8 16#usize)) (pkSeed : List Nat) (seeded : Seeded hashes pkSeed)
    (same_length : outputs.length = blocks.length) :
    tweakable.TweakableHash.hash_blocks hashes blocks outputs ⦃ result =>
      Seeded result.1 pkSeed ∧ result.2.length = blocks.length ∧
      ∀ index, index < blocks.length → (result.2.val[index]?).map outputValues
        = (blocks.val[index]?).map (fun block => blockHash pkSeed (byteValues block.val)) ⦄ := by
  unfold tweakable.TweakableHash.hash_blocks
  apply WP.spec_bind (hash_from_state_spec hashes.hashing hashes.seeded_state blocks outputs same_length)
  rintro ⟨hashing, hashed⟩ ⟨hashed_length, _, all_hashed⟩
  simp only [uncurry_apply_pair, WP.spec_ok]
  refine ⟨seeded, hashed_length, fun index inside => ?_⟩
  rw [all_hashed index inside, seeded.2]
  rfl

end ShrincsProofs.Rust.TweakableHashes
