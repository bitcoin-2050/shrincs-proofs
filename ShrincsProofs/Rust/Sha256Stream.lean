/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

The incremental SHA-256 of the Rust crate (`src/sha256_stream.rs`, with the portable engine of
`src/engine.rs`), as Aeneas translated it. A stream that has absorbed a message holds the hash value of its
whole blocks and the bytes after them; `update` keeps it so, whatever the cuts of the message.
-/
import ShrincsProofs.Rust.Copies
import ShrincsProofs.Rust.Sha256

open Aeneas Aeneas.Std Result
open ShrincsProofs.Spec ShrincsProofs.Spec.Sha256 ShrincsProofs.Rust.Copies ShrincsProofs.Rust.Sha256

namespace ShrincsProofs.Rust.Sha256Stream

open bitcoin2050_shrincs

theorem block_size : params.SHA256_BLOCK_SIZE_BYTES.val = 64 := by simp [params.SHA256_BLOCK_SIZE_BYTES]

/-! ## The pending block -/

theorem shorter_spec (length limit : Std.Usize) :
    (if length > limit then ok limit else ok length) ⦃ shorter => shorter.val = min limit.val length.val ⦄ := by
  split
  · rename_i longer
    have : limit.val < length.val := longer
    simp only [WP.spec_ok]; omega
  · rename_i not_longer
    have : ¬ limit.val < length.val := not_longer
    simp only [WP.spec_ok]; omega

/-- How many bytes of `data` from `position` on a pending block takes. -/
def taken (waiting position length : Nat) : Nat := min (64 - waiting) (length - position)

theorem fill_pending_spec (stream : sha256_stream.Sha256Stream) (data : Slice Std.U8) (position : Std.Usize)
    (room : stream.pending_len_bytes.val ≤ 64) (inside : position.val ≤ data.length) :
    sha256_stream.Sha256Stream.fill_pending stream data position ⦃ result =>
      let copied := taken stream.pending_len_bytes.val position.val data.length
      result.1.val = position.val + copied ∧
      result.2.state = stream.state ∧
      result.2.absorbed_len_bytes = stream.absorbed_len_bytes ∧
      result.2.pending_len_bytes.val = stream.pending_len_bytes.val + copied ∧
      (byteValues result.2.pending.val).take result.2.pending_len_bytes.val
        = (byteValues stream.pending.val).take stream.pending_len_bytes.val
          ++ ((byteValues data.val).drop position.val).take copied ⦄ := by
  have size := block_size
  have data_bound : data.length ≤ Usize.max := by scalar_tac
  unfold sha256_stream.Sha256Stream.fill_pending
  step as ⟨ free, free_is ⟩
  step as ⟨ remaining, remaining_is ⟩
  apply WP.spec_bind (shorter_spec remaining free)
  intro copied copied_is
  have copied_value : copied.val = taken stream.pending_len_bytes.val position.val data.length := by
    unfold taken; scalar_tac
  have copied_small : copied.val ≤ 64 - stream.pending_len_bytes.val := by
    rw [copied_value]; unfold taken; omega
  have copied_inside : copied.val ≤ data.length - position.val := by
    rw [copied_value]; unfold taken; omega
  step as ⟨ pendingEnd, pendingEnd_is ⟩
  step as ⟨ copiedEnd, copiedEnd_is ⟩
  apply WP.spec_bind (write_range stream.pending stream.pending_len_bytes pendingEnd (by omega) (by scalar_tac))
  rintro ⟨lent, giveBack⟩ ⟨lent_length, written⟩
  apply WP.spec_bind (read_range data position copiedEnd (by omega) (by omega))
  rintro source ⟨source_length, source_is⟩
  simp only at lent_length written ⊢
  rw [copy_same_length lent source (by omega)]
  simp only [bind_ok, WP.spec_ok, true_and]
  have before_length : ((byteValues stream.pending.val).take stream.pending_len_bytes.val).length
      = stream.pending_len_bytes.val := by
    rw [List.length_take, byteValues_length]; simp; omega
  have source_values_length : (byteValues source.val).length = copied.val := by
    rw [byteValues_length]; have : source.val.length = source.length := rfl; omega
  refine ⟨by omega, by omega, ?_⟩
  rw [written source (by omega), List.take_append_of_le_length (by rw [List.length_append]; omega),
    List.take_of_length_le (by rw [List.length_append]; omega), source_is, ← copied_value]
  congr 2; omega

/-! ## Whole blocks -/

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

theorem whole_blocks_spec (hashing : engine.HashEngine) (state : Array Std.U32 8#usize) (data : Slice Std.U8)
    (position : Std.Usize) (inside : position.val ≤ data.length) :
    engine.HashEngine.compress_whole_blocks hashing state data position ⦃ result =>
      result.1.val = position.val + 64 * ((data.length - position.val) / 64) ∧
      hashWordsOf result.2.2 = hashBlocks (hashWordsOf state) ((byteValues data.val).drop position.val) ⦄ := by
  have size := block_size
  have data_length : (byteValues data.val).length = data.length := byteValues_length data.val
  unfold engine.HashEngine.compress_whole_blocks engine.HashEngine.compress_whole_blocks_portable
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

/-! ## A stream and the message it has absorbed -/

/-- The stream has absorbed `message`: its state is the hash value after the whole blocks, the bytes after them
wait in the pending block, and it counts the bytes modulo `2 ^ 64`. -/
def Absorbed (stream : sha256_stream.Sha256Stream) (message : List Nat) : Prop :=
  hashWordsOf stream.state = hashBlocks initialHash message ∧
  stream.pending_len_bytes.val = message.length % 64 ∧
  (byteValues stream.pending.val).take (message.length % 64) = message.drop (64 * (message.length / 64)) ∧
  stream.absorbed_len_bytes.val = message.length % 2 ^ 64

/-- Fewer bytes than the pending block lacks: no block is complete. -/
theorem hashBlocks_waiting (start : HashWords) (message more : List Nat)
    (short : message.length % 64 + more.length < 64) :
    hashBlocks start (message ++ more) = hashBlocks start message := by
  have same_blocks : (message ++ more).length / 64 = message.length / 64 := by
    rw [List.length_append]; omega
  rw [← hashBlocks_whole_part start (message ++ more), same_blocks,
    List.take_append_of_le_length (by omega), hashBlocks_whole_part]

/-- The bytes that complete the pending block. -/
theorem hashBlocks_completed (start : HashWords) (message more : List Nat)
    (complete : message.length % 64 + more.length = 64) :
    hashBlocks start (message ++ more)
      = compress (hashBlocks start message)
          (blockWords (message.drop (64 * (message.length / 64)) ++ more)) := by
  have whole : (message.take (64 * (message.length / 64))).length % 64 = 0 := by
    rw [List.length_take]; omega
  have block : (message.drop (64 * (message.length / 64)) ++ more).length = 64 := by
    rw [List.length_append, List.length_drop]; omega
  conv_lhs => rw [← List.take_append_drop (64 * (message.length / 64)) message, List.append_assoc]
  rw [hashBlocks_append start _ _ whole, hashBlocks_whole_part, hashBlocks_block _ _ block]

/-- After the whole blocks, what is left of `data` waits. -/
theorem last_fill_spec (whole : List Nat) (aligned : whole.length % 64 = 0)
    (stream : sha256_stream.Sha256Stream) (data : Slice Std.U8) (first position : Std.Usize)
    (empty : stream.pending_len_bytes.val = 0) (inside : first.val ≤ data.length)
    (position_is : position.val = first.val + 64 * ((data.length - first.val) / 64))
    (state_is : hashWordsOf stream.state
      = hashBlocks (hashBlocks initialHash whole) ((byteValues data.val).drop first.val))
    (counted : stream.absorbed_len_bytes.val = (whole.length + (data.length - first.val)) % 2 ^ 64) :
    sha256_stream.Sha256Stream.fill_pending stream data position ⦃ result =>
      Absorbed result.2 (whole ++ (byteValues data.val).drop first.val) ⦄ := by
  have data_length : (byteValues data.val).length = data.length := byteValues_length data.val
  apply WP.spec_mono (fill_pending_spec stream data position (by omega) (by omega))
  rintro ⟨after, filled⟩ ⟨_, same_state, same_count, waiting, pending⟩
  simp only at *
  have copied : taken stream.pending_len_bytes.val position.val data.length = data.length - position.val := by
    unfold taken; omega
  have total : (whole ++ (byteValues data.val).drop first.val).length
      = whole.length + (data.length - first.val) := by
    rw [List.length_append, List.length_drop, data_length]
  rw [copied, empty] at waiting pending
  have waiting_now : filled.pending_len_bytes.val
      = (whole ++ (byteValues data.val).drop first.val).length % 64 := by rw [total]; omega
  refine ⟨?_, waiting_now, ?_, ?_⟩
  · rw [same_state, state_is, hashBlocks_append initialHash _ _ aligned]
  · have blocks_end : 64 * ((whole ++ (byteValues data.val).drop first.val).length / 64)
        = whole.length + 64 * ((data.length - first.val) / 64) := by rw [total]; omega
    rw [← waiting_now, pending, blocks_end, List.drop_length_add_append, List.drop_drop, ← position_is,
      List.take_zero, List.nil_append, List.take_of_length_le (by rw [List.length_drop]; omega)]
  · rw [same_count, counted, total]

theorem count_bytes (absorbed : Std.U64) (length : Std.Usize) :
    (core.num.U64.wrapping_add absorbed (UScalar.cast .U64 length)).val
      = (absorbed.val + length.val) % 2 ^ 64 := by
  simp [core.num.U64.wrapping_add_val_eq, UScalar.cast_val_eq, U64.size, U64.numBits]

/-- **`update` appends its bytes to the message absorbed**, for every message and every slice. -/
theorem update_spec (stream : sha256_stream.Sha256Stream) (hashing : engine.HashEngine) (data : Slice Std.U8)
    (message : List Nat) (absorbed : Absorbed stream message) :
    sha256_stream.Sha256Stream.update stream hashing data ⦃ result =>
      Absorbed result.1 (message ++ byteValues data.val) ⦄ := by
  have size := block_size
  have data_length : (byteValues data.val).length = data.length := byteValues_length data.val
  have length_value : (Slice.len data).val = data.length := by simp
  have counted : (core.num.U64.wrapping_add stream.absorbed_len_bytes
      (UScalar.cast .U64 (Slice.len data))).val = (message.length + data.length) % 2 ^ 64 := by
    rw [count_bytes, absorbed.2.2.2, length_value]; omega
  obtain ⟨state_is, waiting, pending, _⟩ := absorbed
  unfold sha256_stream.Sha256Stream.update
  simp only [lift, bind_ok]
  split
  · rename_i some_waiting
    have waiting_low : stream.pending_len_bytes.val < 64 := by omega
    apply WP.spec_bind (fill_pending_spec _ data 0#usize (by simp only; omega) (by simp))
    rintro ⟨position, filled⟩ ⟨position_is, filled_state, filled_count, filled_waiting, filled_pending⟩
    dsimp only at position_is filled_state filled_count filled_waiting filled_pending ⊢
    have zero : (0#usize : Std.Usize).val = 0 := rfl
    rw [zero, Nat.zero_add] at position_is
    rw [zero, List.drop_zero] at filled_pending
    rw [waiting] at filled_waiting filled_pending position_is
    rw [zero] at filled_waiting
    rw [pending] at filled_pending
    change WP.spec (if filled.pending_len_bytes < params.SHA256_BLOCK_SIZE_BYTES then _ else _) _
    split
    · rename_i not_full
      have not_full_value : filled.pending_len_bytes.val < 64 := by scalar_tac
      have all_taken : taken (message.length % 64) 0 data.length = data.length := by
        unfold taken at *; omega
      have total : (message ++ byteValues data.val).length = message.length + data.length := by
        rw [List.length_append, data_length]
      rw [all_taken] at filled_waiting filled_pending
      have waiting_now : (message ++ byteValues data.val).length % 64 = filled.pending_len_bytes.val := by
        rw [total]; omega
      simp only [WP.spec_ok]
      refine ⟨?_, waiting_now.symm, ?_, ?_⟩
      · rw [filled_state, state_is, hashBlocks_waiting initialHash _ _ (by omega)]
      · have blocks_end : 64 * ((message ++ byteValues data.val).length / 64)
            = 64 * (message.length / 64) := by rw [total]; omega
        rw [waiting_now, filled_pending, blocks_end, List.drop_append_of_le_length (by omega),
          List.take_of_length_le (by omega)]
      · rw [filled_count, counted, total]
    · rename_i full
      have taken_value : message.length % 64 + taken (message.length % 64) 0 data.length = 64 := by
        have : ¬ filled.pending_len_bytes.val < 64 := by scalar_tac
        unfold taken at *; omega
      have full_block : filled.pending_len_bytes.val = 64 := by omega
      have position_inside : position.val ≤ data.length := by rw [position_is]; unfold taken; omega
      have head_length : ((byteValues data.val).take position.val).length = position.val := by
        rw [List.length_take]; omega
      have block_bytes : byteValues filled.pending.val
          = message.drop (64 * (message.length / 64)) ++ (byteValues data.val).take position.val := by
        rw [position_is, ← filled_pending, full_block,
          List.take_of_length_le (by rw [byteValues_length]; simp)]
      simp only [engine.HashEngine.compress_block, engine.HashEngine.count, lift, bind_ok]
      apply WP.spec_bind (Pₘ := fun result =>
        hashWordsOf result.2 = hashBlocks initialHash (message ++ (byteValues data.val).take position.val))
      · apply WP.spec_bind (compress_block_spec filled.state filled.pending)
        intro stateNext stateNext_is
        simp only [WP.spec_ok]
        rw [stateNext_is, hashBlocks_completed initialHash _ _ (by omega), ← block_bytes, filled_state, state_is]
        rfl
      · rintro ⟨hashingNext, stateNext⟩ stateNext_is
        simp only at stateNext_is ⊢
        apply WP.spec_bind (whole_blocks_spec hashingNext stateNext data position position_inside)
        rintro ⟨positionAfter, hashingAfter, stateAfter⟩ ⟨positionAfter_is, stateAfter_is⟩
        simp only at positionAfter_is stateAfter_is ⊢
        have aligned : (message ++ (byteValues data.val).take position.val).length % 64 = 0 := by
          rw [List.length_append, head_length]; omega
        have counted_now : filled.absorbed_len_bytes.val
            = ((message ++ (byteValues data.val).take position.val).length + (data.length - position.val))
              % 2 ^ 64 := by
          rw [filled_count, counted, List.length_append, head_length]; congr 1; omega
        apply WP.spec_bind (last_fill_spec _ aligned
          { filled with state := stateAfter, pending_len_bytes := 0#usize } data position positionAfter rfl
          position_inside positionAfter_is (by dsimp only; rw [stateAfter_is, stateNext_is]) counted_now)
        rintro ⟨_, result⟩ result_is
        change WP.spec (ok (result, hashingAfter)) _
        simp only [WP.spec_ok]
        rw [List.append_assoc, List.take_append_drop] at result_is
        exact result_is
  · rename_i none_waiting
    have zero_waiting : stream.pending_len_bytes.val = 0 := by scalar_tac
    have aligned : message.length % 64 = 0 := by omega
    apply WP.spec_bind (whole_blocks_spec hashing stream.state data 0#usize (by simp))
    rintro ⟨positionAfter, hashingAfter, stateAfter⟩ ⟨positionAfter_is, stateAfter_is⟩
    simp only at positionAfter_is stateAfter_is ⊢
    apply WP.spec_bind (last_fill_spec message aligned
      { stream with
        state := stateAfter
        absorbed_len_bytes := core.num.U64.wrapping_add stream.absorbed_len_bytes
          (UScalar.cast .U64 (Slice.len data)) }
      data 0#usize positionAfter zero_waiting (by simp) positionAfter_is
      (by dsimp only; rw [stateAfter_is, state_is]) counted)
    rintro ⟨_, result⟩ result_is
    change WP.spec (ok (result, hashingAfter)) _
    simp only [WP.spec_ok]
    exact result_is

/-! ## The first message absorbed -/

/-- **`resume` continues after a first message of whole blocks**, whose hash value it is given. -/
theorem resume_spec (state : Array Std.U32 8#usize) (count : Std.U64) (first : List Nat)
    (aligned : first.length % 64 = 0) (state_is : hashWordsOf state = hashBlocks initialHash first)
    (count_is : count.val = first.length) :
    sha256_stream.Sha256Stream.resume state count ⦃ stream => Absorbed stream first ⦄ := by
  have count_bound : count.val < 2 ^ 64 := count.bv.isLt
  unfold sha256_stream.Sha256Stream.resume
  simp only [WP.spec_ok]
  refine ⟨state_is, ?_, ?_, ?_⟩
  · rw [aligned]; rfl
  · rw [aligned, List.take_zero, List.drop_of_length_le (by omega)]
  · dsimp only; omega

theorem initial_state : hashWordsOf sha256_portable.INITIAL_STATE = initialHash := by
  unfold sha256_portable.INITIAL_STATE
  rw [hashWordsOf_make]
  rfl

/-- **`new` has absorbed nothing.** -/
theorem new_spec : sha256_stream.Sha256Stream.new ⦃ stream => Absorbed stream [] ⦄ := by
  unfold sha256_stream.Sha256Stream.new
  exact resume_spec _ _ [] rfl (by rw [initial_state, hashBlocks_short _ _ (by simp)]) rfl

/-! ## The end of a message (sections 5.1.1 and 6.2.2, step 4) -/

/-- The zeros after the first byte of a padding. -/
def zeroCount (waiting : Nat) : Nat := (119 - waiting) % 64

theorem length_field_offset : sha256_stream.LENGTH_FIELD_OFFSET ⦃ offset => offset.val = 56 ⦄ := by
  have size := block_size
  have field : sha256_stream.LENGTH_FIELD_SIZE_BYTES.val = 8 := by simp [sha256_stream.LENGTH_FIELD_SIZE_BYTES]
  unfold sha256_stream.LENGTH_FIELD_OFFSET
  step as ⟨ offset, offset_is ⟩
  omega

theorem padding_spec (waiting : Std.Usize) (bits : Std.U64) (low : waiting.val < 64) :
    sha256_stream.padding waiting bits ⦃ result =>
      result.2.val ≤ 72 ∧
      (byteValues result.1.val).take result.2.val
        = [0x80] ++ List.replicate (zeroCount waiting.val) 0 ++ bigEndian 8 bits.val ⦄ := by
  have size := block_size
  have field : sha256_stream.LENGTH_FIELD_SIZE_BYTES.val = 8 := by simp [sha256_stream.LENGTH_FIELD_SIZE_BYTES]
  unfold sha256_stream.padding
  step as ⟨ next, next_is ⟩
  step as ⟨ used, used_is ⟩
  apply WP.spec_bind length_field_offset; intro offset offset_is
  step as ⟨ sum, sum_is ⟩
  step as ⟨ difference, difference_is ⟩
  step as ⟨ zeros, zeros_is ⟩
  rw [size] at used_is zeros_is
  have zeros_value : zeros.val = zeroCount waiting.val := by unfold zeroCount; omega
  have zeros_low : zeros.val < 64 := by omega
  step as ⟨ started, started_is ⟩
  step as ⟨ lengthOffset, lengthOffset_is ⟩
  step as ⟨ paddingLength, paddingLength_is ⟩
  apply WP.spec_bind (write_range started lengthOffset paddingLength (by omega) (by scalar_tac))
  rintro ⟨lent, giveBack⟩ ⟨lent_length, written⟩
  have source_length : (Array.to_slice (core.num.U64.to_be_bytes bits)).length = 8 := by simp [Array.to_slice]
  dsimp only at lent_length written
  simp only [lift, bind_ok]
  change WP.spec (do
    let copied ← core.slice.Slice.copy_from_slice core.marker.CopyU8 lent
      (Array.to_slice (core.num.U64.to_be_bytes bits))
    ok (giveBack copied, paddingLength)) _
  rw [copy_same_length lent _ (by omega)]
  simp only [bind_ok, WP.spec_ok]
  refine ⟨by omega, ?_⟩
  have started_values : byteValues started.val = 0x80 :: List.replicate 71 0 := by
    rw [started_is]
    simp [byteValues, sha256_stream.PADDING_START_BYTE, Array.repeat, List.replicate]
  have field_values : byteValues (Array.to_slice (core.num.U64.to_be_bytes bits)).val = bigEndian 8 bits.val := by
    rw [← u64_bytes bits]; simp [Array.to_slice]
  have start_values : (byteValues started.val).take lengthOffset.val
      = [0x80] ++ List.replicate (zeroCount waiting.val) 0 := by
    have one_more : lengthOffset.val = zeroCount waiting.val + 1 := by omega
    rw [started_values, one_more, List.take_succ_cons, List.take_replicate, Nat.min_eq_left (by omega)]
    rfl
  rw [written _ (by omega), start_values, field_values, List.take_append_of_le_length, List.take_of_length_le]
  · simp only [List.length_append, List.length_replicate, bigEndian_length, List.length_cons, List.length_nil]
    omega
  · simp only [List.length_append, List.length_replicate, bigEndian_length, List.length_cons, List.length_nil]
    omega

/-- What the loop that writes the digest keeps true: the bytes of the first words, then zeros. -/
def DigestInvariant (state : Array Std.U32 8#usize) (current : Array Std.U8 32#usize × Std.Usize) : Prop :=
  let (digest, word) := current
  word.val ≤ 8 ∧
  byteValues digest.val = (state.val.take word.val).flatMap (fun value => bigEndian 4 value.val)
    ++ List.replicate (32 - 4 * word.val) 0

theorem bytes_of_words_length (words : List Std.U32) :
    (words.flatMap fun value => bigEndian 4 value.val).length = 4 * words.length := by
  induction words with
  | nil => rfl
  | cons word rest inductive_step =>
    rw [List.flatMap_cons, List.length_append, bigEndian_length, inductive_step, List.length_cons]; omega

theorem state_to_digest_spec (state : Array Std.U32 8#usize) :
    sha256_stream.state_to_digest state ⦃ digest =>
      byteValues digest.val = digestBytes (hashWordsOf state) ⦄ := by
  have words : sha256_portable.STATE_WORDS.val = 8 := by simp [sha256_portable.STATE_WORDS]
  have word_size : sha256_portable.WORD_SIZE_BYTES.val = 4 := by simp [sha256_portable.WORD_SIZE_BYTES]
  have state_length : state.val.length = 8 := by simp
  unfold sha256_stream.state_to_digest sha256_stream.state_to_digest_loop
  apply loop.spec_decr_nat (fun current => 8 - current.2.val) (DigestInvariant state)
  · rintro ⟨digest, word⟩ ⟨word_low, digest_is⟩
    unfold sha256_stream.state_to_digest_loop.body
    dsimp only at word_low digest_is ⊢
    split
    · rename_i more
      have word_inside : word.val < 8 := by scalar_tac
      step as ⟨ firstByte, firstByte_is ⟩
      step as ⟨ lastByte, lastByte_is ⟩
      rw [word_size] at firstByte_is lastByte_is
      apply WP.spec_bind (write_range digest firstByte lastByte (by omega) (by scalar_tac))
      rintro ⟨lent, giveBack⟩ ⟨lent_length, written⟩
      step as ⟨ value, value_is ⟩
      have source_length : (Array.to_slice (core.num.U32.to_be_bytes value)).length = 4 := by simp [Array.to_slice]
      simp only [lift, bind_ok]
      rw [copy_same_length lent _ (by dsimp only at lent_length; omega)]
      simp only [bind_ok]
      step as ⟨ nextWord, nextWord_is ⟩
      have value_values : byteValues (Array.to_slice (core.num.U32.to_be_bytes value)).val
          = bigEndian 4 value.val := by
        rw [← u32_bytes value]; simp [Array.to_slice]
      have done_length : ((state.val.take word.val).flatMap fun value => bigEndian 4 value.val).length
          = firstByte.val := by
        rw [bytes_of_words_length, List.length_take, state_length, Nat.min_eq_left (by omega)]; omega
      have next_words : state.val.take nextWord.val = state.val.take word.val ++ [value] := by
        rw [nextWord_is, List.take_add_one, value_is]; simp [word_inside]
      unfold DigestInvariant
      dsimp only at written ⊢
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [written _ (by omega), value_values, digest_is, next_words, List.flatMap_append,
        ← done_length, List.take_left, List.drop_append, List.drop_replicate, done_length,
        List.drop_of_length_le (by omega), List.nil_append]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      congr 2; omega
    · rename_i no_more
      have finished : word.val = 8 := by scalar_tac
      simp only [WP.spec_ok]
      rw [digest_is, finished, List.take_of_length_le (by omega)]
      obtain ⟨a, b, c, d, e, f, g, h, rfl⟩ := eight_words state
      rw [hashWordsOf_make]
      simp only [Array.make_val, digestBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil, Nat.sub_self,
        Nat.reduceMul, List.replicate_zero]
      rfl
  · refine ⟨by simp, ?_⟩
    simp [byteValues, Array.repeat]

/-- **`finalize` gives the SHA-256 of the message absorbed**, below the length FIPS 180-4 allows. -/
theorem finalize_spec (stream : sha256_stream.Sha256Stream) (hashing : engine.HashEngine) (message : List Nat)
    (absorbed : Absorbed stream message) (allowed : message.length < 2 ^ 61) :
    sha256_stream.Sha256Stream.finalize stream hashing ⦃ result =>
      byteValues result.1.val = sha256 message ⦄ := by
  have bits_value : (core.num.U64.wrapping_mul stream.absorbed_len_bytes sha256_stream.BITS_PER_BYTE).val
      = 8 * message.length := by
    have eight : sha256_stream.BITS_PER_BYTE.val = 8 := by simp [sha256_stream.BITS_PER_BYTE]
    rw [core.num.U64.wrapping_mul_val_eq, absorbed.2.2.2, eight]
    have modulus : UScalar.size .U64 = 2 ^ 64 := by simp [U64.size, U64.numBits]
    rw [modulus]
    omega
  have waiting := absorbed.2.1
  unfold sha256_stream.Sha256Stream.finalize
  simp only [lift, bind_ok]
  apply WP.spec_bind (padding_spec stream.pending_len_bytes _ (by omega))
  rintro ⟨paddingBytes, paddingLength⟩ ⟨paddingLength_low, padding_is⟩
  apply WP.spec_bind (read_prefix paddingBytes paddingLength (by simpa using paddingLength_low))
  intro range range_is
  have padded : message ++ byteValues range.val = pad message := by
    dsimp only at padding_is
    rw [range_is, padding_is, bits_value, waiting, pad, zeroCount]
    simp only [List.append_assoc]
  apply WP.spec_bind (update_spec stream hashing range message absorbed)
  rintro ⟨finished, hashingAfter⟩ finished_is
  dsimp only at finished_is
  rw [padded] at finished_is
  apply WP.spec_bind (state_to_digest_spec finished.state)
  intro digest digest_is
  simp only [WP.spec_ok]
  rw [digest_is, finished_is.1, sha256]

end ShrincsProofs.Rust.Sha256Stream
