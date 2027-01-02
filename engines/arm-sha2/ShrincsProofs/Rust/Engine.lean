/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

What the proofs above need of the engine, in the build of the crate for 64-bit Arm processors with the feature `arm-sha2`:
the portable engine, and the SHA-2 instructions. Every theorem holds for both, whichever the caller chooses.
-/
import ShrincsProofs.Rust.PortableEngine
import ShrincsProofs.Rust.ArmHashes

open Aeneas Aeneas.Std Result
open ShrincsProofs.Spec ShrincsProofs.Spec.Sha256 ShrincsProofs.Rust.Copies ShrincsProofs.Rust.Sha256
open ShrincsProofs.Rust.ArmLanes ShrincsProofs.Rust.ArmHashes ShrincsProofs.Rust.Chunks

open bitcoin2050_shrincs

namespace ShrincsProofs.Rust.Sha256Stream

/-- One lane, whose message is cut into blocks: it ends with the hash of these blocks. -/
theorem one_lane_spec (instructions : sha256_arm_lanes.ArmSha2Lanes) (state : Array Std.U32 8#usize)
    (groups : Slice (BlockGroup 1#usize)) :
    sha256_arm_lanes.ArmSha2Lanes.compress_lanes instructions (Array.make 1#usize [state]) groups ⦃ after =>
      hashWordsOf (after.val[0]'(by simp)) = hashBlocks (hashWordsOf state)
        (groups.val.flatMap fun group => group.val.flatMap fun block => byteValues block.val) ⦄ := by
  apply WP.spec_mono (compress_lanes_spec instructions (Array.make 1#usize [state]) groups (by simp) (by simp))
  intro after after_is
  have lane := after_is ⟨0, by simp⟩
  have same_message : messageOfLane groups.val (⟨0, by simp⟩ : Fin (1#usize).val)
      = groups.val.flatMap fun group => group.val.flatMap fun block => byteValues block.val := by
    rw [messageOfLane]
    apply List.flatMap_congr
    intro group _
    obtain ⟨block, block_is⟩ := List.length_eq_one_iff.mp (by simp : group.val.length = 1)
    simp [block_is]
  rw [same_message] at lane
  simpa [Array.make_val] using lane

/-- The bytes of chunks are the bytes of their items. -/
theorem flatMap_twice {first second third : Type} (items : List first) (one : first → List second)
    (two : second → List third) : (items.flatMap one).flatMap two = items.flatMap fun item => (one item).flatMap two := by
  rw [List.flatMap_assoc]

theorem whole_blocks_spec (hashing : engine.HashEngine) (state : Array Std.U32 8#usize) (data : Slice Std.U8)
    (position : Std.Usize) (inside : position.val ≤ data.length) :
    engine.HashEngine.compress_whole_blocks hashing state data position ⦃ result =>
      result.1.val = position.val + 64 * ((data.length - position.val) / 64) ∧
      hashWordsOf result.2.2 = hashBlocks (hashWordsOf state) ((byteValues data.val).drop position.val) ⦄ := by
  unfold engine.HashEngine.compress_whole_blocks
  split
  · exact whole_blocks_portable_spec _ state data position inside
  · rename_i instructions _
    have size := block_size
    have data_length : data.val.length = data.length := rfl
    have data_bound : data.length ≤ Usize.max := by scalar_tac
    obtain ⟨⟨before, remaining⟩, split_is, _, remaining_length, _, remaining_is⟩ :=
      value_of_spec (core.slice.Slice.split_at.spec data position (by scalar_tac))
    simp only [split_is, bind_ok, uncurry_apply_pair, as_chunks_is 64#usize remaining (by simp),
      as_chunks_is 1#usize (wholeChunks 64#usize remaining) (by simp), engine.HashEngine.count, lift,
      core.array.from_mut]
    apply WP.spec_bind (one_lane_spec instructions state _)
    intro after after_is
    have count : (Slice.len (wholeChunks 64#usize remaining)).val = (data.length - position.val) / 64 := by
      rw [Slice.len_val, Slice.length, wholeChunks_length]
      have : remaining.val.length = data.length - position.val := remaining_length
      rw [this]; simp
    step as ⟨ absorbed, absorbed_is ⟩
    step as ⟨ next, next_is ⟩
    refine ⟨by rw [next_is, absorbed_is, count, size]; omega, ?_⟩
    have all_groups := chunks_join 1#usize (wholeChunks 64#usize remaining)
    have none_left : (afterChunks 1#usize (wholeChunks 64#usize remaining)).val = [] := by simp [afterChunks]
    rw [none_left, List.append_nil] at all_groups
    have whole_blocks : (wholeChunks 64#usize remaining).val.flatMap (fun block => block.val)
        = remaining.val.take (64 * (remaining.val.length / 64)) := by
      have joined := chunks_join 64#usize remaining
      have cut := List.take_append_drop (64 * (remaining.val.length / 64)) remaining.val
      have tail_is : (afterChunks 64#usize remaining).val = remaining.val.drop (64 * (remaining.val.length / 64)) := by
        simp [afterChunks]
      rw [tail_is] at joined
      exact List.append_cancel_right (joined.trans cut.symm)
    rw [after_is, ← flatMap_twice, all_groups]
    have bytes_are : ((wholeChunks 64#usize remaining).val.flatMap fun block => byteValues block.val)
        = (byteValues remaining.val).take (64 * ((byteValues remaining.val).length / 64)) := by
      rw [byteValues_length, byteValues, ← List.map_take, ← whole_blocks, List.map_flatMap]
      rfl
    rw [bytes_are, hashBlocks_whole_part, remaining_is, byteValues, List.map_drop]
    rfl

end ShrincsProofs.Rust.Sha256Stream

namespace ShrincsProofs.Rust.TweakableHashes

theorem compress_block_of_engine (hashing : engine.HashEngine) (state : Array Std.U32 8#usize)
    (block : Array Std.U8 64#usize) :
    engine.HashEngine.compress_block hashing state block ⦃ result =>
      hashWordsOf result.2 = compress (hashWordsOf state) (blockWords (byteValues block.val)) ⦄ := by
  unfold engine.HashEngine.compress_block engine.HashEngine.count
  simp only [lift, bind_ok]
  split
  · apply WP.spec_bind (compress_block_spec state block)
    intro next next_is
    simp only [WP.spec_ok]
    exact next_is
  · rename_i instructions _
    simp only [core.array.from_ref, core.slice.raw.from_ref, core.array.from_mut, bind_ok, uncurry_apply_pair]
    apply WP.spec_bind (Sha256Stream.one_lane_spec instructions state _)
    intro after after_is
    simp only [WP.spec_ok]
    rw [after_is]
    simp only [Slice.from_val, Array.make_val, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact hashBlocks_block _ _ (by rw [byteValues_length]; simp)

/-- Many blocks on the instructions, whatever the count of compressions. -/
theorem run_whole_spec (instructions : sha256_arm_lanes.ArmSha2Lanes) (start : Array Std.U32 8#usize)
    (blocks : Slice (Array Std.U8 64#usize)) (outputs : Slice (Array Std.U8 16#usize))
    (same_length : outputs.length = blocks.length) :
    sha256_arm_lanes.ArmSha2Lanes.run_whole instructions start (whole_work.Work.Blocks { blocks, outputs }) ⦃ result =>
      ∃ hashed, result = (some (Slice.len blocks), whole_work.Work.Blocks { blocks, outputs := hashed }) ∧
        FirstHashed (hashWordsOf start) blocks hashed blocks.length ⦄ := by
  unfold sha256_arm_lanes.ArmSha2Lanes.run_whole
  apply WP.spec_bind (Pₘ := fun result => ∃ hashed, result = (Slice.len blocks, whole_work.Work.Blocks { blocks, outputs := hashed }) ∧
    FirstHashed (hashWordsOf start) blocks hashed blocks.length)
  · unfold arm_tweakable.run
    apply WP.spec_bind (start_load_spec start)
    intro self start_is
    unfold arm_tweakable.Blocks.run
    dsimp only
    obtain ⟨hashed, hashed_is, hashed_are⟩ :=
      value_of_spec (hash_all_blocks_spec self _ start_is blocks outputs same_length)
    simp only [hashed_is, bind_ok, uncurry_apply_pair, WP.spec_ok]
    exact ⟨hashed, rfl, hashed_are⟩
  · rintro _ ⟨hashed, rfl, hashed_are⟩
    simp only [uncurry_apply_pair, WP.spec_ok]
    exact ⟨hashed, rfl, hashed_are⟩

theorem hash_block_from_state_spec (hashing : engine.HashEngine) (state : Array Std.U32 8#usize)
    (block : Array Std.U8 64#usize) :
    engine.HashEngine.hash_block_from_state hashing state block ⦃ result =>
      byteValues result.1.val
        = (digestBytes (compress (hashWordsOf state) (blockWords (byteValues block.val)))).take 16 ⦄ := by
  unfold engine.HashEngine.hash_block_from_state engine.HashEngine.count
  simp only [lift, bind_ok]
  split
  · apply WP.spec_bind (compress_block_spec state block)
    intro next next_is
    apply WP.spec_bind (truncated_digest_spec next)
    intro output output_is
    simp only [WP.spec_ok]
    rw [output_is, next_is]
    rfl
  · rename_i instructions _
    simp only [core.slice.raw.from_ref, core.slice.raw.from_mut, bind_ok, uncurry_apply_pair]
    apply WP.spec_bind (run_whole_spec instructions state _ _ (by simp))
    rintro _ ⟨hashed, rfl, hashed_length, _, hashed_are⟩
    simp only [uncurry_apply_pair, WP.spec_ok]
    have one : hashed.val.length = 1 := by
      have : hashed.val.length = hashed.length := rfl
      rw [this, hashed_length]; simp
    obtain ⟨output, output_is⟩ := List.length_eq_one_iff.mp one
    have first := hashed_are 0 (by simp)
    rw [output_is] at first ⊢
    simpa [outputValues, hashFrom] using first

theorem hash_from_state_spec (hashing : engine.HashEngine) (start : Array Std.U32 8#usize)
    (blocks : Slice (Array Std.U8 64#usize)) (outputs : Slice (Array Std.U8 16#usize))
    (same_length : outputs.length = blocks.length) :
    engine.HashEngine.hash_from_state hashing start blocks outputs ⦃ result =>
      FirstHashed (hashWordsOf start) blocks result.2 blocks.length ⦄ := by
  unfold engine.HashEngine.hash_from_state
  split
  · exact hash_from_state_portable_spec _ start blocks outputs same_length
  · rename_i instructions kind_is
    unfold engine.HashEngine.does_whole
    simp only [kind_is]
    apply WP.spec_bind (Pₘ := fun result => ∃ count hashed,
      result = (true, count, whole_work.Work.Blocks { blocks, outputs := hashed }) ∧
        FirstHashed (hashWordsOf start) blocks hashed blocks.length)
    · apply WP.spec_bind (run_whole_spec instructions start blocks outputs same_length)
      rintro _ ⟨hashed, rfl, hashed_are⟩
      simp only [uncurry_apply_pair, engine.HashEngine.count, lift, bind_ok, WP.spec_ok]
      exact ⟨_, hashed, rfl, hashed_are⟩
    · rintro _ ⟨count, hashed, rfl, hashed_are⟩
      simp only [uncurry_apply_pair, WP.spec_ok]
      exact hashed_are

/-- The same, for an engine of any kind: one of them needs the count of blocks to leave room for the eight places of its
last turn. -/
theorem hash_from_state_within_spec (hashing : engine.HashEngine) (start : Array Std.U32 8#usize)
    (blocks : Slice (Array Std.U8 64#usize)) (outputs : Slice (Array Std.U8 16#usize))
    (same_length : outputs.length = blocks.length) (_few : blocks.length + 8 ≤ Usize.max) :
    engine.HashEngine.hash_from_state hashing start blocks outputs ⦃ result =>
      FirstHashed (hashWordsOf start) blocks result.2 blocks.length ⦄ :=
  hash_from_state_spec hashing start blocks outputs same_length

end ShrincsProofs.Rust.TweakableHashes
