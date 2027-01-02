/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

What the proofs above need of the engine, in the build that is read here: the default one, whose only engine is the
portable one. The folder `engines` of this repository has this file for each other build, with the same names. Two more
files are in the same case, `EngineCounts.lean` and `EngineKeys.lean`; nothing else changes from one build to the other.
-/
import ShrincsProofs.Rust.PortableEngine

open Aeneas Aeneas.Std Result
open ShrincsProofs.Spec ShrincsProofs.Spec.Sha256 ShrincsProofs.Rust.Copies ShrincsProofs.Rust.Sha256

open bitcoin2050_shrincs

namespace ShrincsProofs.Rust.Sha256Stream

theorem whole_blocks_spec (hashing : engine.HashEngine) (state : Array Std.U32 8#usize) (data : Slice Std.U8)
    (position : Std.Usize) (inside : position.val ≤ data.length) :
    engine.HashEngine.compress_whole_blocks hashing state data position ⦃ result =>
      result.1.val = position.val + 64 * ((data.length - position.val) / 64) ∧
      hashWordsOf result.2.2 = hashBlocks (hashWordsOf state) ((byteValues data.val).drop position.val) ⦄ := by
  unfold engine.HashEngine.compress_whole_blocks
  exact whole_blocks_portable_spec hashing state data position inside

end ShrincsProofs.Rust.Sha256Stream

namespace ShrincsProofs.Rust.TweakableHashes

theorem compress_block_of_engine (hashing : engine.HashEngine) (state : Array Std.U32 8#usize)
    (block : Array Std.U8 64#usize) :
    engine.HashEngine.compress_block hashing state block ⦃ result =>
      hashWordsOf result.2 = compress (hashWordsOf state) (blockWords (byteValues block.val)) ⦄ := by
  unfold engine.HashEngine.compress_block engine.HashEngine.count
  simp only [lift, bind_ok]
  apply WP.spec_bind (compress_block_spec state block)
  intro next next_is
  simp only [WP.spec_ok]
  exact next_is

theorem hash_block_from_state_spec (hashing : engine.HashEngine) (state : Array Std.U32 8#usize)
    (block : Array Std.U8 64#usize) :
    engine.HashEngine.hash_block_from_state hashing state block ⦃ result =>
      byteValues result.1.val
        = (digestBytes (compress (hashWordsOf state) (blockWords (byteValues block.val)))).take 16 ⦄ := by
  unfold engine.HashEngine.hash_block_from_state engine.HashEngine.count
  simp only [lift, bind_ok]
  apply WP.spec_bind (compress_block_spec state block)
  intro next next_is
  apply WP.spec_bind (truncated_digest_spec next)
  intro output output_is
  simp only [WP.spec_ok]
  rw [output_is, next_is]
  rfl

theorem hash_from_state_spec (hashing : engine.HashEngine) (start : Array Std.U32 8#usize)
    (blocks : Slice (Array Std.U8 64#usize)) (outputs : Slice (Array Std.U8 16#usize))
    (same_length : outputs.length = blocks.length) :
    engine.HashEngine.hash_from_state hashing start blocks outputs ⦃ result =>
      FirstHashed (hashWordsOf start) blocks result.2 blocks.length ⦄ := by
  unfold engine.HashEngine.hash_from_state
  exact hash_from_state_portable_spec hashing start blocks outputs same_length

/-- The same, for an engine of any kind: one of them needs the count of blocks to leave room for the eight places of its
last turn. -/
theorem hash_from_state_within_spec (hashing : engine.HashEngine) (start : Array Std.U32 8#usize)
    (blocks : Slice (Array Std.U8 64#usize)) (outputs : Slice (Array Std.U8 16#usize))
    (same_length : outputs.length = blocks.length) (_few : blocks.length + 8 ≤ Usize.max) :
    engine.HashEngine.hash_from_state hashing start blocks outputs ⦃ result =>
      FirstHashed (hashWordsOf start) blocks result.2 blocks.length ⦄ :=
  hash_from_state_spec hashing start blocks outputs same_length

end ShrincsProofs.Rust.TweakableHashes
