/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

The portable engine of the Rust crate (`src/engine.rs`), as Aeneas translated it: the whole blocks of a message, and
many blocks from one state. It is in every build of the crate, next to the instructions of the processor in some.
-/
import ShrincsProofs.Rust.Addresses
import ShrincsProofs.Rust.Sha256

open Aeneas Aeneas.Std Result
open ShrincsProofs.Spec ShrincsProofs.Spec.Sha256 ShrincsProofs.Rust.Copies ShrincsProofs.Rust.Sha256
open ShrincsProofs.Rust.Addresses

open bitcoin2050_shrincs

namespace ShrincsProofs.Rust.Sha256Stream

theorem block_size : params.SHA256_BLOCK_SIZE_BYTES.val = 64 := by simp [params.SHA256_BLOCK_SIZE_BYTES]

/-- The first 64 bytes of a list, compressed; then the rest. -/
theorem hashBlocks_step (start : HashWords) (bytes : List Nat) (enough : 64 ≤ bytes.length) :
    hashBlocks start bytes = hashBlocks (compress start (blockWords (bytes.take 64))) (bytes.drop 64) := by
  have length : (bytes.take 64).length = 64 := by rw [List.length_take]; omega
  conv_lhs => rw [← List.take_append_drop 64 bytes]
  rw [hashBlocks_append start _ _ (by omega), hashBlocks_block start _ length]

/-- A block of `data`, read as an array. -/
theorem block_at_spec (range : Slice Std.U8) (length : range.length = 64) :
    core.array.TryFromSharedArraySlice.try_from 64#usize range ⦃ result =>
      ∃ block : Array Std.U8 64#usize, result = core.result.Result.Ok block ∧ block.val = range.val ⦄ := by
  have lengths : range.len = 64#usize := by
    apply UScalar.eq_of_val_eq
    simpa [Slice.len_val] using length
  simp only [core.array.TryFromSharedArraySlice.try_from, lengths, ↓reduceDIte, WP.spec_ok]
  exact ⟨_, rfl, by simp⟩

/-- What the loop over whole blocks keeps true. -/
def BlocksInvariant (data : Slice Std.U8) (first : Std.Usize) (start : Array Std.U32 8#usize)
    (current : engine.HashEngine × Array Std.U32 8#usize × Std.Usize) : Prop :=
  let (_, state, position) := current
  first.val ≤ position.val ∧ position.val ≤ data.length ∧ (position.val - first.val) % 64 = 0 ∧
  hashBlocks (hashWordsOf state) ((byteValues data.val).drop position.val)
    = hashBlocks (hashWordsOf start) ((byteValues data.val).drop first.val)

theorem whole_blocks_portable_spec (hashing : engine.HashEngine) (state : Array Std.U32 8#usize) (data : Slice Std.U8)
    (position : Std.Usize) (inside : position.val ≤ data.length) :
    engine.HashEngine.compress_whole_blocks_portable hashing state data position ⦃ result =>
      result.1.val = position.val + 64 * ((data.length - position.val) / 64) ∧
      hashWordsOf result.2.2 = hashBlocks (hashWordsOf state) ((byteValues data.val).drop position.val) ⦄ := by
  have size := block_size
  have data_length : (byteValues data.val).length = data.length := byteValues_length data.val
  unfold engine.HashEngine.compress_whole_blocks_portable
    engine.HashEngine.compress_whole_blocks_portable_loop
  apply loop.spec_decr_nat (fun current => data.length - current.2.2.val) (BlocksInvariant data position state)
  · rintro ⟨engineNow, stateNow, positionNow⟩ ⟨after_first, before_end, aligned, holds⟩
    unfold engine.HashEngine.compress_whole_blocks_portable_loop.body
    simp only at *
    step as ⟨ remaining, remaining_is ⟩
    have remaining_value : remaining.val = data.length - positionNow.val := by scalar_tac
    split
    · rename_i whole_block
      have enough : 64 ≤ data.length - positionNow.val := by scalar_tac
      step as ⟨ blockEnd, blockEnd_is ⟩
      apply WP.spec_bind (read_range data positionNow blockEnd (by omega) (by omega))
      rintro range ⟨range_length, range_is⟩
      apply WP.spec_bind (block_at_spec range (by omega))
      rintro _ ⟨block, rfl, block_is⟩
      simp only
      apply WP.spec_bind (compress_block_spec stateNow block)
      intro stateNext stateNext_is
      simp only [engine.HashEngine.count, lift, bind_ok, WP.spec_ok, BlocksInvariant]
      have block_bytes : blockEnd.val - positionNow.val = 64 := by omega
      refine ⟨⟨by omega, by omega, by omega, ?_⟩, by omega⟩
      have next_values : List.map (fun byte : Std.U8 => byte.val) block.val
          = ((byteValues data.val).drop positionNow.val).take 64 := by
        rw [block_is, ← block_bytes, ← range_is]; rfl
      rw [stateNext_is, next_values, ← holds,
        hashBlocks_step _ ((byteValues data.val).drop positionNow.val) (by rw [List.length_drop]; omega),
        List.drop_drop]
      congr 2; omega
    · rename_i no_block
      have short : data.length - positionNow.val < 64 := by scalar_tac
      simp only [WP.spec_ok]
      refine ⟨by omega, ?_⟩
      rw [← holds, hashBlocks_short _ _ (by rw [List.length_drop]; omega)]
  · exact ⟨le_refl _, inside, by simp, rfl⟩

theorem bytes_of_words_length (words : List Std.U32) :
    (words.flatMap fun value => bigEndian 4 value.val).length = 4 * words.length := by
  induction words with
  | nil => rfl
  | cons word rest inductive_step =>
    rw [List.flatMap_cons, List.length_append, bigEndian_length, inductive_step, List.length_cons]; omega

end ShrincsProofs.Rust.Sha256Stream

namespace ShrincsProofs.Rust.TweakableHashes

theorem hash_size : params.HASH_SIZE_BYTES.val = 16 := by simp [params.HASH_SIZE_BYTES]

/-- What the loop that writes the first four words keeps true. -/
def TruncatedInvariant (state : Array Std.U32 8#usize) (current : Array Std.U8 16#usize × Std.Usize) : Prop :=
  let (output, word) := current
  word.val ≤ 4 ∧
  byteValues output.val = (state.val.take word.val).flatMap (fun value => bigEndian 4 value.val)
    ++ List.replicate (16 - 4 * word.val) 0

theorem first_words_of_digest (state : Array Std.U32 8#usize) :
    (state.val.take 4).flatMap (fun value => bigEndian 4 value.val)
      = (digestBytes (hashWordsOf state)).take 16 := by
  obtain ⟨a, b, c, d, e, f, g, h, rfl⟩ := eight_words state
  rw [hashWordsOf_make]
  simp only [Array.make_val, digestBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.take_succ_cons,
    List.take_zero]
  rfl

theorem truncated_digest_spec (state : Array Std.U32 8#usize) :
    engine.truncated_digest state ⦃ output =>
      byteValues output.val = (digestBytes (hashWordsOf state)).take 16 ⦄ := by
  have size := hash_size
  have word_size : sha256_portable.WORD_SIZE_BYTES.val = 4 := by simp [sha256_portable.WORD_SIZE_BYTES]
  have state_length : state.val.length = 8 := by simp
  unfold engine.truncated_digest engine.truncated_digest_loop
  apply loop.spec_decr_nat (fun current => 4 - current.2.val) (TruncatedInvariant state)
  · rintro ⟨output, word⟩ ⟨word_low, output_is⟩
    unfold engine.truncated_digest_loop.body
    dsimp only at word_low output_is ⊢
    step as ⟨ wordCount, wordCount_is ⟩
    rw [size, word_size] at wordCount_is
    split
    · rename_i more
      have word_inside : word.val < 4 := by scalar_tac
      step as ⟨ firstByte, firstByte_is ⟩
      step as ⟨ lastByte, lastByte_is ⟩
      rw [word_size] at firstByte_is lastByte_is
      have done_length : ((state.val.take word.val).flatMap fun value => bigEndian 4 value.val).length
          = firstByte.val := by
        rw [Sha256Stream.bytes_of_words_length, List.length_take, state_length, Nat.min_eq_left (by omega)]; omega
      obtain ⟨⟨lent, giveBack⟩, lent_is, lent_length, written⟩ := value_of_spec (write_after output firstByte lastByte
        _ _ output_is done_length (by omega) (by scalar_tac))
      obtain ⟨value, value_read, value_is⟩ := value_of_spec (Array.index_usize_spec state word (by simp; omega))
      have source_length : (Array.to_slice (core.num.U32.to_be_bytes value)).length = 4 := by simp [Array.to_slice]
      have written_now := written (Array.to_slice (core.num.U32.to_be_bytes value)) (by omega)
      rw [to_slice_values, u32_bytes] at written_now
      dsimp only at lent_length written_now
      have copied := copy_same_length lent (Array.to_slice (core.num.U32.to_be_bytes value)) (by omega)
      simp only [lift, lent_is, bind_ok, uncurry_apply_pair, value_read, copied]
      step as ⟨ nextWord, nextWord_is ⟩
      have next_words : state.val.take nextWord.val = state.val.take word.val ++ [value] := by
        rw [nextWord_is, List.take_add_one, value_is]; simp [show word.val < 8 by omega]
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [written_now, next_words, List.flatMap_append]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.drop_replicate]
      congr 2; omega
    · rename_i no_more
      have finished : word.val = 4 := by scalar_tac
      simp only [WP.spec_ok]
      rw [output_is, finished, first_words_of_digest]
      simp
  · refine ⟨by simp, ?_⟩
    simp [byteValues, Array.repeat]

/-- What compressing a block into a state gives, first 16 bytes. -/
def hashFrom (start : HashWords) (block : Array Std.U8 64#usize) : List Nat :=
  (digestBytes (compress start (blockWords (byteValues block.val)))).take 16

/-- The values of an output. -/
def outputValues (output : Array Std.U8 16#usize) : List Nat := byteValues output.val

/-- The first `done` outputs are the hashes of the first `done` blocks. -/
def FirstHashed (start : HashWords) (blocks : Slice (Array Std.U8 64#usize))
    (outputs : Slice (Array Std.U8 16#usize)) (done : Nat) : Prop :=
  outputs.length = blocks.length ∧ done ≤ blocks.length ∧
  ∀ index, index < done → (outputs.val[index]?).map outputValues = (blocks.val[index]?).map (hashFrom start)

/-- One more output, for the block at the same place. -/
theorem one_more_hashed (start : HashWords) (blocks : Slice (Array Std.U8 64#usize))
    (outputs : Slice (Array Std.U8 16#usize)) (place : Std.Usize) (output : Array Std.U8 16#usize)
    (block : Array Std.U8 64#usize) (first_hashed : FirstHashed start blocks outputs place.val)
    (inside : place.val < blocks.length) (block_is : blocks.val[place.val]? = some block)
    (output_is : outputValues output = hashFrom start block) :
    FirstHashed start blocks (outputs.set place output) (place.val + 1) := by
  obtain ⟨same_length, _, hashed⟩ := first_hashed
  have outputs_length : outputs.val.length = blocks.length := same_length
  refine ⟨by simpa using same_length, by omega, fun index below => ?_⟩
  rw [Slice.set_val_eq, List.getElem?_set]
  by_cases here : place.val = index
  · subst here
    rw [ite_eq_left rfl, ite_eq_left (by omega), block_is]
    simp [output_is]
  · rw [ite_eq_right here]
    exact hashed index (by omega)

/-- Two neighbours of a slice, read as an array. -/
theorem pair_at (blocks : Slice (Array Std.U8 64#usize)) (first stop : Std.Usize) (stop_is : stop.val = first.val + 2)
    (inside : stop.val ≤ blocks.length) :
    ∃ range blockA blockB,
      core.slice.index.SliceIndexRangeUsizeSlice.index { start := first, «end» := stop } blocks = ok range ∧
      core.array.TryFromSharedArraySlice.try_from 2#usize range
        = ok (core.result.Result.Ok (Array.make 2#usize [blockA, blockB])) ∧
      blocks.val[first.val]? = some blockA ∧ blocks.val[first.val + 1]? = some blockB := by
  have blocks_length : blocks.val.length = blocks.length := rfl
  have bounds : first ≤ stop ∧ stop.val ≤ blocks.length := ⟨by scalar_tac, inside⟩
  have two : (blocks.val.drop first.val).take (stop.val - first.val)
      = [blocks.val[first.val]'(by omega), blocks.val[first.val + 1]'(by omega)] := by
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
      show stop.val - first.val = 2 by omega]
    rfl
  obtain ⟨range, range_is, range_values⟩ : ∃ range : Slice (Array Std.U8 64#usize),
      core.slice.index.SliceIndexRangeUsizeSlice.index { start := first, «end» := stop } blocks = ok range ∧
      range.val = (blocks.val.drop first.val).take (stop.val - first.val) := by
    simp only [core.slice.index.SliceIndexRangeUsizeSlice.index, bounds, and_self, ↓reduceIte, List.slice]
    exact ⟨_, rfl, Slice.from_val _ _⟩
  rw [two] at range_values
  have range_length : range.len = 2#usize := by
    apply UScalar.eq_of_val_eq
    simp [range_values]
  refine ⟨range, blocks.val[first.val]'(by omega), blocks.val[first.val + 1]'(by omega), range_is, ?_, ?_, ?_⟩
  · simp only [core.array.TryFromSharedArraySlice.try_from, range_length, ↓reduceDIte]
    congr 2
    apply Std.Array.ext
    rw [Array.from_val, Array.make_val, range_values]
  · exact List.getElem?_eq_getElem (by omega)
  · exact List.getElem?_eq_getElem (by omega)

theorem hash_from_state_portable_spec (hashing : engine.HashEngine) (start : Array Std.U32 8#usize)
    (blocks : Slice (Array Std.U8 64#usize)) (outputs : Slice (Array Std.U8 16#usize))
    (same_length : outputs.length = blocks.length) :
    engine.HashEngine.hash_from_state_portable hashing start blocks outputs ⦃ result =>
      FirstHashed (hashWordsOf start) blocks result.2 blocks.length ⦄ := by
  unfold engine.HashEngine.hash_from_state_portable engine.HashEngine.count
    engine.HashEngine.hash_from_state_portable_loop
  simp only [lift, bind_ok]
  apply WP.spec_bind (Pₘ := fun result : Slice (Array Std.U8 16#usize) × Std.Usize =>
    FirstHashed (hashWordsOf start) blocks result.1 result.2.val ∧ blocks.length < result.2.val + 2)
  · apply loop.spec_decr_nat (fun current => blocks.length - current.2.val)
      (fun current => FirstHashed (hashWordsOf start) blocks current.1 current.2.val)
    · rintro ⟨current, place⟩ first_hashed
      have place_low := first_hashed.2.1
      have current_length := first_hashed.1
      unfold engine.HashEngine.hash_from_state_portable_loop.body
      dsimp only at first_hashed place_low current_length ⊢
      step as ⟨ remaining, remaining_is ⟩
      split
      · rename_i pair_left
        have pair_inside : place.val + 2 ≤ blocks.length := by scalar_tac
        step as ⟨ stop, stop_is ⟩
        obtain ⟨range, blockA, blockB, range_is, pair_is, blockA_is, blockB_is⟩ :=
          pair_at blocks place stop (by simpa using stop_is) (by omega)
        simp only [range_is, pair_is, bind_ok]
        apply WP.spec_bind (compress_two_blocks_spec start start blockA blockB)
        rintro _ ⟨stateA, stateB, rfl, stateA_is, stateB_is⟩
        simp only [read_first, read_second, bind_ok]
        apply WP.spec_bind (truncated_digest_spec stateA)
        intro outputA outputA_is
        obtain ⟨with_a, with_a_is, with_a_value⟩ := value_of_spec (Slice.update_spec current place outputA (by omega))
        simp only [with_a_is, bind_ok]
        apply WP.spec_bind (truncated_digest_spec stateB)
        intro outputB outputB_is
        step as ⟨ second, second_is ⟩
        have after_a := one_more_hashed _ _ _ _ outputA blockA first_hashed (by omega) blockA_is
          (by rw [outputValues, outputA_is, stateA_is]; rfl)
        rw [← with_a_value, ← second_is] at after_a
        obtain ⟨with_b, with_b_is, with_b_value⟩ := value_of_spec (Slice.update_spec with_a second outputB
          (by have := after_a.1; omega))
        simp only [with_b_is, bind_ok, WP.spec_ok]
        have after_b := one_more_hashed _ _ _ _ outputB blockB after_a (by omega) (by rw [second_is]; exact blockB_is)
          (by rw [outputValues, outputB_is, stateB_is]; rfl)
        rw [← with_b_value] at after_b
        have two_more : stop.val = second.val + 1 := by omega
        refine ⟨?_, by omega⟩
        rw [two_more]
        exact after_b
      · rename_i no_pair
        simp only [WP.spec_ok]
        exact ⟨first_hashed, by scalar_tac⟩
    · exact ⟨same_length, by simp, fun index below => absurd below (by simp)⟩
  · rintro ⟨current, place⟩ ⟨first_hashed, at_most_one⟩
    have place_low := first_hashed.2.1
    have current_length := first_hashed.1
    simp only [uncurry_apply_pair]
    dsimp only at first_hashed at_most_one place_low current_length ⊢
    split
    · rename_i one_left
      have inside : place.val < blocks.length := by scalar_tac
      obtain ⟨block, block_read, block_value⟩ := value_of_spec (Slice.index_usize_spec blocks place inside)
      have block_is : blocks.val[place.val]? = some block := by rw [block_value]; simp [inside]
      simp only [block_read, bind_ok]
      apply WP.spec_bind (compress_block_spec start block)
      intro state state_is
      apply WP.spec_bind (truncated_digest_spec state)
      intro output output_is
      obtain ⟨updated, updated_is, updated_value⟩ := value_of_spec (Slice.update_spec current place output (by omega))
      simp only [updated_is, bind_ok, WP.spec_ok, updated_value]
      have all_done : blocks.length = place.val + 1 := by omega
      rw [all_done]
      exact one_more_hashed _ _ _ _ _ block first_hashed inside block_is
        (by rw [outputValues, output_is, state_is]; rfl)
    · rename_i none_left
      simp only [WP.spec_ok]
      have all_done : place.val = blocks.length := by scalar_tac
      rw [← all_done]
      exact first_hashed

end ShrincsProofs.Rust.TweakableHashes
