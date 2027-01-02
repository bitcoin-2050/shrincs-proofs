/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

What the proofs above need of the engine, in the build of the crate with the feature `x86-avx2`: the portable engine,
the SHA instructions of x86-64, and eight blocks at once in AVX2 registers. Every theorem holds for the three, whichever
the caller chooses.
-/
import ShrincsProofs.Rust.PortableEngine
import ShrincsProofs.Rust.Sha256
import ShrincsProofs.Rust.X86Hashes
import ShrincsProofs.Rust.Avx2Blocks

open Aeneas Aeneas.Std Result
open ShrincsProofs.Spec ShrincsProofs.Spec.Sha256 ShrincsProofs.Rust.Copies ShrincsProofs.Rust.Sha256
open ShrincsProofs.Rust.X86Lanes ShrincsProofs.Rust.X86Hashes ShrincsProofs.Rust.Chunks

open bitcoin2050_shrincs

namespace ShrincsProofs.Rust.Sha256Stream

/-- One lane, whose message is cut into blocks, with the SHA instructions: it ends with the hash of these blocks. -/
theorem one_lane_sha_spec (instructions : sha256_x86_lanes.X86ShaNiLanes) (state : Array Std.U32 8#usize)
    (groups : Slice (BlockGroup 1#usize)) :
    sha256_x86_lanes.X86ShaNiLanes.compress_lanes instructions (Array.make 1#usize [state]) groups ⦃ after =>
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

/-- The same for the two kinds of instructions: a lone message is hashed by the portable code when they are those of
AVX2, which would gain nothing. -/
theorem one_lane_spec (instructions : instruction_lanes.sha_or_avx2.X86Lanes) (state : Array Std.U32 8#usize)
    (groups : Slice (BlockGroup 1#usize)) :
    instruction_lanes.sha_or_avx2.X86Lanes.compress_lanes instructions (Array.make 1#usize [state]) groups ⦃ after =>
      hashWordsOf (after.val[0]'(by simp)) = hashBlocks (hashWordsOf state)
        (groups.val.flatMap fun group => group.val.flatMap fun block => byteValues block.val) ⦄ := by
  unfold instruction_lanes.sha_or_avx2.X86Lanes.compress_lanes
  cases instructions with
  | ShaNi lanes => exact one_lane_sha_spec lanes state groups
  | Avx2 lanes => exact Avx2Blocks.one_lane_portable_spec lanes state groups

/-- The bytes of chunks are the bytes of their items. -/
theorem flatMap_twice {first second third : Type} (items : List first) (one : first → List second)
    (two : second → List third) : (items.flatMap one).flatMap two = items.flatMap fun item => (one item).flatMap two :=
      by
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

/-- Many blocks on the SHA instructions, whatever the count of compressions. -/
theorem run_whole_sha_spec (instructions : sha256_x86_lanes.X86ShaNiLanes) (start : Array Std.U32 8#usize)
    (blocks : Slice (Array Std.U8 64#usize)) (outputs : Slice (Array Std.U8 16#usize))
    (same_length : outputs.length = blocks.length) :
    sha256_x86_lanes.X86ShaNiLanes.run_whole instructions start (whole_work.Work.Blocks { blocks, outputs }) ⦃ result =>
      ∃ hashed, result = (some (Slice.len blocks), whole_work.Work.Blocks { blocks, outputs := hashed }) ∧
        FirstHashed (hashWordsOf start) blocks hashed blocks.length ⦄ := by
  unfold sha256_x86_lanes.X86ShaNiLanes.run_whole
  dsimp only
  apply WP.spec_bind (hash_blocks_with_instructions_spec start blocks outputs same_length)
  intro hashed hashed_are
  simp only [WP.spec_ok]
  exact ⟨hashed, rfl, hashed_are⟩

/-- One block from a state, on the portable engine. -/
theorem portable_block_spec (hashing : engine.HashEngine) (portable : hashing.engine.kind = engine.EngineKind.Portable)
    (state : Array Std.U32 8#usize) (block : Array Std.U8 64#usize) :
    engine.HashEngine.hash_block_from_state hashing state block ⦃ result =>
      outputValues result.1 = hashFrom (hashWordsOf state) block ⦄ := by
  unfold engine.HashEngine.hash_block_from_state engine.HashEngine.count
  simp only [lift, bind_ok, portable]
  apply WP.spec_bind (compress_block_spec state block)
  intro next next_is
  apply WP.spec_bind (truncated_digest_spec next)
  intro output output_is
  simp only [WP.spec_ok]
  rw [outputValues, output_is, next_is]
  rfl

/-- Many blocks in AVX2 registers; a lone one is hashed by the portable code. -/
theorem avx2_blocks_spec (from_ : avx2_hashes.Start) (start : Array Std.U32 8#usize)
    (start_is : ∀ place, place < 8 → Avx2Rounds.stateAt from_.state place = hashWordsOf start)
    (blocks : Slice (Array Std.U8 64#usize)) (outputs : Slice (Array Std.U8 16#usize))
    (same_length : outputs.length = blocks.length) (few : blocks.length + 8 ≤ Usize.max) :
    avx2_tweakable.Blocks.run { blocks, outputs } from_ start ⦃ result =>
      ∃ hashed, result = (Slice.len blocks, { blocks, outputs := hashed }) ∧
        FirstHashed (hashWordsOf start) blocks hashed blocks.length ⦄ := by
  have all := Avx2Blocks.hash_all_blocks_spec from_ (hashWordsOf start) start_is blocks outputs same_length few
  unfold avx2_tweakable.Blocks.run
  by_cases one : Slice.len blocks = 1#usize
  · have one_block : blocks.length = 1 := by rw [← Slice.len_val, one]; rfl
    have one_output : Slice.len outputs = 1#usize := by
      apply UScalar.eq_of_val_eq
      rw [Slice.len_val, same_length, one_block]; rfl
    obtain ⟨block, block_is⟩ := List.length_eq_one_iff.mp (show blocks.val.length = 1 from one_block)
    obtain ⟨output, output_is⟩ := List.length_eq_one_iff.mp (show outputs.val.length = 1 by
      rw [← one_block]; exact same_length)
    simp only [one, one_output, ite_true, engine.Sha256Engine.portable, engine.HashEngine.new, bind_ok,
      Loops.slice_read blocks 0#usize block (by rw [block_is]; rfl)]
    apply WP.spec_bind (portable_block_spec _ rfl start block)
    rintro ⟨hash, _⟩ hash_is
    simp only [uncurry_apply_pair, slice_write outputs 0#usize output hash (by rw [output_is]; rfl), bind_ok,
      WP.spec_ok]
    have first : FirstHashed (hashWordsOf start) blocks outputs (0#usize).val :=
      ⟨same_length, Nat.zero_le _, fun index before => absurd before (Nat.not_lt_zero _)⟩
    have hashed := one_more_hashed (hashWordsOf start) blocks outputs 0#usize hash block first (by
      rw [one_block]; decide)
      (by rw [block_is]; rfl) hash_is
    exact ⟨_, rfl, by rw [one_block]; exact hashed⟩
  · simp only [one, ite_false]
    apply WP.spec_bind all
    intro hashed hashed_are
    rw [WP.spec_ok]
    exact ⟨hashed, rfl, hashed_are⟩

/-- Many blocks on the instructions, of either kind, whatever the count of compressions. -/
theorem run_whole_spec (instructions : instruction_lanes.sha_or_avx2.X86Lanes) (start : Array Std.U32 8#usize)
    (blocks : Slice (Array Std.U8 64#usize)) (outputs : Slice (Array Std.U8 16#usize))
    (same_length : outputs.length = blocks.length) (few : blocks.length + 8 ≤ Usize.max) :
    instruction_lanes.sha_or_avx2.X86Lanes.run_whole instructions start
      (whole_work.Work.Blocks { blocks, outputs }) ⦃ result =>
      ∃ hashed, result = (some (Slice.len blocks), whole_work.Work.Blocks { blocks, outputs := hashed }) ∧
        FirstHashed (hashWordsOf start) blocks hashed blocks.length ⦄ := by
  unfold instruction_lanes.sha_or_avx2.X86Lanes.run_whole
  cases instructions with
  | ShaNi lanes => exact run_whole_sha_spec lanes start blocks outputs same_length
  | Avx2 lanes =>
    dsimp only
    unfold avx2_lanes.Avx2Lanes.run_whole avx2_tweakable.run
    apply WP.spec_bind (Pₘ := fun result => ∃ hashed,
      result = (Slice.len blocks, whole_work.Work.Blocks { blocks, outputs := hashed }) ∧
      FirstHashed (hashWordsOf start) blocks hashed blocks.length)
    · apply WP.spec_bind (Avx2Rounds.load_spec start)
      intro from_ start_is
      dsimp only
      apply WP.spec_bind (Pₘ := fun result => ∃ hashed,
        result = (Slice.len blocks, whole_work.Work.Blocks { blocks, outputs := hashed }) ∧
        FirstHashed (hashWordsOf start) blocks hashed blocks.length)
      · apply WP.spec_bind (avx2_blocks_spec from_ start start_is blocks outputs same_length few)
        rintro _ ⟨hashed, rfl, hashed_are⟩
        simp only [uncurry_apply_pair, WP.spec_ok]
        exact ⟨hashed, rfl, hashed_are⟩
      · rintro _ ⟨hashed, rfl, hashed_are⟩
        simp only [uncurry_apply_pair, avx2_vectors.clear_registers,
          core.core_arch.x86.avx._mm256_zeroall, bind_ok, WP.spec_ok]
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
    apply WP.spec_bind (run_whole_spec instructions state _ _ (by simp) (by simp; scalar_tac))
    rintro _ ⟨hashed, rfl, hashed_length, _, hashed_are⟩
    simp only [uncurry_apply_pair, WP.spec_ok]
    have one : hashed.val.length = 1 := by
      have : hashed.val.length = hashed.length := rfl
      rw [this, hashed_length]; simp
    obtain ⟨output, output_is⟩ := List.length_eq_one_iff.mp one
    have first := hashed_are 0 (by simp)
    rw [output_is] at first ⊢
    simpa [outputValues, hashFrom] using first

/-- Many blocks from a state, on an engine of any kind. -/
theorem hash_from_state_within_spec (hashing : engine.HashEngine) (start : Array Std.U32 8#usize)
    (blocks : Slice (Array Std.U8 64#usize)) (outputs : Slice (Array Std.U8 16#usize))
    (same_length : outputs.length = blocks.length) (few : blocks.length + 8 ≤ Usize.max) :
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
    · apply WP.spec_bind (run_whole_spec instructions start blocks outputs same_length few)
      rintro _ ⟨hashed, rfl, hashed_are⟩
      simp only [uncurry_apply_pair, engine.HashEngine.count, lift, bind_ok, WP.spec_ok]
      exact ⟨_, hashed, rfl, hashed_are⟩
    · rintro _ ⟨count, hashed, rfl, hashed_are⟩
      simp only [uncurry_apply_pair, WP.spec_ok]
      exact hashed_are

end ShrincsProofs.Rust.TweakableHashes
