/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

Many blocks from the state of a key: `hash_blocks` of `src/tweakable.rs`, as Aeneas translated it, in the build of the
crate with the feature `x86-avx2`.

The AVX2 code takes the blocks by eight, and counts up to seven places past the last one: the theorem asks for a count
of blocks that leaves room for this in a `usize`. No slice of Rust is longer: its bytes, 64 for each block, are at most
half of what a `usize` counts. Each call inside the crate proves the bound.
-/
import ShrincsProofs.Rust.TweakableHashes

open Aeneas Aeneas.Std Result
open ShrincsProofs.Spec ShrincsProofs.Spec.Sha256 ShrincsProofs.Rust.Copies

namespace ShrincsProofs.Rust.TweakableHashes

open bitcoin2050_shrincs

/-- **`hash_blocks` hashes each block from the state of the key**, into the output at its place. -/
theorem hash_blocks_spec (hashes : tweakable.TweakableHash) (blocks : Slice (Array Std.U8 64#usize))
    (outputs : Slice (Array Std.U8 16#usize)) (pkSeed : List Nat) (seeded : Seeded hashes pkSeed)
    (same_length : outputs.length = blocks.length) (few : blocks.length + 8 ≤ Usize.max) :
    tweakable.TweakableHash.hash_blocks hashes blocks outputs ⦃ result =>
      Seeded result.1 pkSeed ∧ result.2.length = blocks.length ∧
      ∀ index, index < blocks.length → (result.2.val[index]?).map outputValues
        = (blocks.val[index]?).map (fun block => blockHash pkSeed (byteValues block.val)) ⦄ :=
  hash_blocks_within_spec hashes blocks outputs pkSeed seeded same_length few

end ShrincsProofs.Rust.TweakableHashes
