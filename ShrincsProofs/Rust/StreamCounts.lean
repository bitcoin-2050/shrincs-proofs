/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

The blocks counted for one hash of the crate: a stream that absorbs a message piece by piece
(`src/sha256_stream.rs`), the two digests of a message (`src/message_digest.rs`) and the tweakable hashes
(`src/tweakable.rs`), as Aeneas translated them. Only the lengths matter, never the bytes.
-/
import ShrincsProofs.Rust.EngineCounts
import ShrincsProofs.Rust.MessageDigest
import ShrincsProofs.Rust.TweakableHashes
import ShrincsProofs.Spec.Compressions

open Aeneas Aeneas.Std Result
open ShrincsProofs.Spec ShrincsProofs.Rust.Copies ShrincsProofs.Rust.EngineCounts ShrincsProofs.Rust.MessageDigest
open ShrincsProofs.Rust.Returned ShrincsProofs.Rust.Sha256Stream

namespace ShrincsProofs.Rust.StreamCounts

open bitcoin2050_shrincs

/-! ## A stream -/

/-- A stream that holds `length` bytes. Since `start`, the engine has counted their whole blocks, except the first
`known` ones, whose hash value the stream was given. -/
structure Streamed (start : engine.HashEngine) (known : Nat) (stream : sha256_stream.Sha256Stream)
    (hashing : engine.HashEngine) (length : Nat) : Prop where
  waiting : stream.pending_len_bytes.val = length % 64
  known_blocks : known ≤ length / 64
  counted : Counted start hashing (length / 64 - known)

/-- What `update` counts: the blocks that its bytes complete. -/
theorem update_counted {stream : sha256_stream.Sha256Stream} {hashing : engine.HashEngine} {data : Slice Std.U8}
    {length : Nat} (waiting : stream.pending_len_bytes.val = length % 64)
    {answer : sha256_stream.Sha256Stream × engine.HashEngine}
    (returned : sha256_stream.Sha256Stream.update stream hashing data = ok answer) :
    answer.1.pending_len_bytes.val = (length + data.length) % 64 ∧
      Counted hashing answer.2 ((length + data.length) / 64 - length / 64) := by
  have size := block_size
  have zero : (0#usize : Std.Usize).val = 0 := rfl
  unfold sha256_stream.Sha256Stream.update at returned
  simp only [lift, bind_ok] at returned
  split at returned
  · obtain ⟨⟨position, filled⟩, filled_is, returned⟩ := first_part returned
    obtain ⟨position_is, _, _, filled_waiting, _⟩ :=
      kept (fill_pending_spec _ data 0#usize (by dsimp only; omega) (by simp)) filled_is
    simp only [uncurry_apply_pair] at returned
    dsimp only at position_is filled_waiting
    rw [waiting, zero] at position_is filled_waiting
    unfold taken at position_is filled_waiting
    split at returned
    · rename_i not_full
      have not_full_value : filled.pending_len_bytes.val < 64 := by scalar_tac
      rw [Result.ok.injEq] at returned
      subst returned
      refine ⟨by dsimp only; omega, ?_⟩
      rw [show (length + data.length) / 64 - length / 64 = 0 by omega]
      exact counted_nothing hashing
    · rename_i full
      have full_value : ¬ filled.pending_len_bytes.val < 64 := by scalar_tac
      obtain ⟨⟨hashing1, state1⟩, block_is, returned⟩ := first_part returned
      simp only [uncurry_apply_pair] at returned
      obtain ⟨⟨position2, hashing2, state2⟩, blocks_are, returned⟩ := first_part returned
      simp only [uncurry_apply_pair] at returned
      obtain ⟨⟨position3, last⟩, last_is, returned⟩ := first_part returned
      rw [uncurry_apply_pair, Result.ok.injEq] at returned
      subst returned
      have inside : position.val ≤ data.length := by omega
      have position2_is := (kept (whole_blocks_spec hashing1 state1 data position inside) blocks_are).1
      have last_filled := kept (fill_pending_spec _ data position2 (by dsimp only; omega)
        (by dsimp only at position2_is; omega)) last_is
      have last_waiting := last_filled.2.2.2.1
      dsimp only at position2_is last_waiting ⊢
      unfold taken at last_waiting
      refine ⟨by omega, ?_⟩
      rw [show (length + data.length) / 64 - length / 64 = 1 + (data.length - position.val) / 64 by omega]
      exact (compress_block_counted block_is).and_then (compress_whole_blocks_counted inside blocks_are)
  · rename_i none_waiting
    have zero_waiting : stream.pending_len_bytes.val = 0 := by scalar_tac
    obtain ⟨⟨position2, hashing2, state2⟩, blocks_are, returned⟩ := first_part returned
    simp only [uncurry_apply_pair] at returned
    obtain ⟨⟨position3, last⟩, last_is, returned⟩ := first_part returned
    rw [uncurry_apply_pair, Result.ok.injEq] at returned
    subst returned
    have position2_is := (kept (whole_blocks_spec hashing stream.state data 0#usize (by simp)) blocks_are).1
    have last_filled := kept (fill_pending_spec _ data position2 (by dsimp only; omega)
      (by dsimp only at position2_is; omega)) last_is
    have last_waiting := last_filled.2.2.2.1
    have counted := compress_whole_blocks_counted (by simp) blocks_are
    dsimp only at position2_is last_waiting counted ⊢
    unfold taken at last_waiting
    refine ⟨by omega, ?_⟩
    rwa [show (length + data.length) / 64 - length / 64 = (data.length - (0#usize : Std.Usize).val) / 64 by omega]

section
variable {start : engine.HashEngine} {known : Nat} {stream : sha256_stream.Sha256Stream}
  {hashing : engine.HashEngine} {length : Nat} (streamed : Streamed start known stream hashing length)
include streamed

/-- **`update` counts the blocks of its bytes, whatever the cuts of the message.** -/
theorem Streamed.update {data : Slice Std.U8} {answer : sha256_stream.Sha256Stream × engine.HashEngine}
    (returned : sha256_stream.Sha256Stream.update stream hashing data = ok answer) :
    Streamed start known answer.1 answer.2 (length + data.length) := by
  obtain ⟨waiting, counted⟩ := update_counted streamed.waiting returned
  have known_blocks := streamed.known_blocks
  refine ⟨waiting, by omega, ?_⟩
  rw [show (length + data.length) / 64 - known
    = (length / 64 - known) + ((length + data.length) / 64 - length / 64) by omega]
  exact streamed.counted.and_then counted

/-- **`finalize` has counted the blocks of the whole message, padding included.** -/
theorem Streamed.finalize {answer : Array Std.U8 32#usize × engine.HashEngine}
    (returned : sha256_stream.Sha256Stream.finalize stream hashing = ok answer) :
    Counted start answer.2 (sha256Blocks length - known) := by
  have waiting := streamed.waiting
  unfold sha256_stream.Sha256Stream.finalize at returned
  simp only [lift, bind_ok] at returned
  obtain ⟨⟨padding, paddingLength⟩, padding_is, returned⟩ := first_part returned
  simp only [uncurry_apply_pair] at returned
  obtain ⟨paddingLength_low, padding_bytes⟩ := kept (padding_spec stream.pending_len_bytes _ (by omega)) padding_is
  obtain ⟨range, range_is, returned⟩ := first_part returned
  have range_bytes := kept (read_prefix padding paddingLength (by simpa using paddingLength_low)) range_is
  obtain ⟨⟨finished, hashing1⟩, finished_is, returned⟩ := first_part returned
  simp only [uncurry_apply_pair] at returned
  obtain ⟨digest, _, returned⟩ := first_part returned
  rw [Result.ok.injEq] at returned
  subst returned
  have range_length : range.length = 1 + zeroCount stream.pending_len_bytes.val + 8 := by
    have same_length : range.val.length = range.length := rfl
    rw [← same_length, ← byteValues_length, range_bytes, padding_bytes]
    simp only [List.length_append, List.length_singleton, List.length_replicate, Spec.Sha256.bigEndian_length]
  have counted := (streamed.update finished_is).counted
  dsimp only at counted ⊢
  have all_blocks : (length + (1 + (119 - length % 64) % 64 + 8)) / 64 = sha256Blocks length := by
    unfold sha256Blocks
    omega
  rwa [range_length, waiting, zeroCount, all_blocks] at counted

end

/-- **`resume` starts after the blocks it is told of**: nothing of them is counted again. -/
theorem resume_streamed {state : Array Std.U32 8#usize} {absorbed : Std.U64} (known : Nat)
    (hashing : engine.HashEngine) {stream : sha256_stream.Sha256Stream}
    (returned : sha256_stream.Sha256Stream.resume state absorbed = ok stream) :
    Streamed hashing known stream hashing (64 * known) := by
  unfold sha256_stream.Sha256Stream.resume at returned
  simp only [Result.ok.injEq] at returned
  subst returned
  have zero : (0#usize : Std.Usize).val = 0 := rfl
  refine ⟨by dsimp only; omega, by omega, ?_⟩
  rw [show 64 * known / 64 - known = 0 by omega]
  exact counted_nothing hashing

/-! ## The digests of a message -/

theorem to_slice_length {α : Type} {length : Std.Usize} (array : Array α length) :
    (Array.to_slice array).length = length.val := by simp [Array.to_slice]

theorem stream_of_the_key_streamed {hashing : engine.HashEngine} {key : message_digest.DigestKey}
    {answer : sha256_stream.Sha256Stream × engine.HashEngine}
    (returned : message_digest.stream_of_the_key hashing key = ok answer) :
    Streamed hashing 0 answer.1 answer.2 (16 + 16) := by
  unfold message_digest.stream_of_the_key sha256_stream.Sha256Stream.new at returned
  simp only [lift, bind_ok] at returned
  obtain ⟨stream, stream_is, returned⟩ := first_part returned
  obtain ⟨⟨stream1, hashing1⟩, stream1_is, returned⟩ := first_part returned
  simp only [uncurry_apply_pair] at returned
  have streamed := ((resume_streamed 0 hashing stream_is).update stream1_is).update returned
  rw [to_slice_length, to_slice_length] at streamed
  exact streamed

theorem absorb_into_streamed {start hashing : engine.HashEngine} {known length : Nat}
    {stream : sha256_stream.Sha256Stream} {bound : message_digest.BoundMessage}
    (streamed : Streamed start known stream hashing length)
    {answer : sha256_stream.Sha256Stream × engine.HashEngine}
    (returned : message_digest.BoundMessage.absorb_into bound stream hashing = ok answer) :
    Streamed start known answer.1 answer.2 (length + (boundValues bound).length) := by
  unfold message_digest.BoundMessage.absorb_into at returned
  simp only [lift, bind_ok] at returned
  obtain ⟨⟨stream1, hashing1⟩, stream1_is, returned⟩ := first_part returned
  simp only [uncurry_apply_pair] at returned
  obtain ⟨⟨stream2, hashing2⟩, stream2_is, returned⟩ := first_part returned
  simp only [uncurry_apply_pair] at returned
  obtain ⟨⟨stream3, hashing3⟩, stream3_is, returned⟩ := first_part returned
  simp only [uncurry_apply_pair] at returned
  have absorbed := (((streamed.update stream1_is).update stream2_is).update stream3_is).update returned
  have bound_length : (boundValues bound).length = (Array.to_slice bound.header).length + bound.context.length
      + (Array.to_slice bound.bound_root).length + bound.message.length := by
    simp [boundValues, byteValues_length, Array.to_slice, Nat.add_assoc]
  rw [bound_length]
  simpa only [Nat.add_assoc] using absorbed

/-- **`stateful_message_digest` counts the blocks of `H_msg_sf`.** -/
theorem stateful_message_digest_counted {hashing : engine.HashEngine} {key : message_digest.DigestKey}
    {position : Array Std.U8 9#usize} {bound : message_digest.BoundMessage}
    {answer : Array Std.U8 32#usize × engine.HashEngine}
    (returned : message_digest.stateful_message_digest hashing key position bound = ok answer) :
    Counted hashing answer.2 (statefulDigestBlocks (boundValues bound).length) := by
  unfold message_digest.stateful_message_digest at returned
  simp only [lift, bind_ok] at returned
  obtain ⟨⟨inner0, hashing1⟩, inner0_is, returned⟩ := first_part returned
  simp only [uncurry_apply_pair] at returned
  obtain ⟨⟨inner1, hashing2⟩, inner1_is, returned⟩ := first_part returned
  simp only [uncurry_apply_pair] at returned
  obtain ⟨⟨inner2, hashing3⟩, inner2_is, returned⟩ := first_part returned
  simp only [uncurry_apply_pair] at returned
  obtain ⟨⟨inner3, hashing4⟩, inner3_is, returned⟩ := first_part returned
  simp only [uncurry_apply_pair] at returned
  obtain ⟨⟨inner, hashing5⟩, inner_is, returned⟩ := first_part returned
  simp only [uncurry_apply_pair] at returned
  obtain ⟨⟨outer0, hashing6⟩, outer0_is, returned⟩ := first_part returned
  simp only [uncurry_apply_pair] at returned
  obtain ⟨⟨outer1, hashing7⟩, outer1_is, returned⟩ := first_part returned
  simp only [uncurry_apply_pair] at returned
  obtain ⟨⟨outer2, hashing8⟩, outer2_is, returned⟩ := first_part returned
  simp only [uncurry_apply_pair] at returned
  have first := (absorb_into_streamed (((stream_of_the_key_streamed inner0_is).update inner1_is).update inner2_is)
    inner3_is).finalize inner_is
  have second := (((stream_of_the_key_streamed outer0_is).update outer1_is).update outer2_is).finalize returned
  simp only [to_slice_length] at first second
  exact first.and_then second

/-- **`stateless_message_digest` counts the blocks of `H_msg_sl`.** -/
theorem stateless_message_digest_counted {hashing : engine.HashEngine} {key : message_digest.DigestKey}
    {bound : message_digest.BoundMessage} {answer : Array Std.U8 32#usize × engine.HashEngine}
    (returned : message_digest.stateless_message_digest hashing key bound = ok answer) :
    Counted hashing answer.2 (statelessDigestBlocks (boundValues bound).length) := by
  unfold message_digest.stateless_message_digest at returned
  simp only [lift, bind_ok] at returned
  obtain ⟨⟨inner0, hashing1⟩, inner0_is, returned⟩ := first_part returned
  simp only [uncurry_apply_pair] at returned
  obtain ⟨⟨inner1, hashing2⟩, inner1_is, returned⟩ := first_part returned
  simp only [uncurry_apply_pair] at returned
  obtain ⟨⟨inner2, hashing3⟩, inner2_is, returned⟩ := first_part returned
  simp only [uncurry_apply_pair] at returned
  obtain ⟨⟨inner, hashing4⟩, inner_is, returned⟩ := first_part returned
  simp only [uncurry_apply_pair] at returned
  obtain ⟨⟨outer0, hashing5⟩, outer0_is, returned⟩ := first_part returned
  simp only [uncurry_apply_pair] at returned
  obtain ⟨⟨outer1, hashing6⟩, outer1_is, returned⟩ := first_part returned
  simp only [uncurry_apply_pair] at returned
  obtain ⟨⟨outer2, hashing7⟩, outer2_is, returned⟩ := first_part returned
  simp only [uncurry_apply_pair] at returned
  have first := (absorb_into_streamed ((stream_of_the_key_streamed inner0_is).update inner1_is) inner2_is).finalize
    inner_is
  have second := (((stream_of_the_key_streamed outer0_is).update outer1_is).update outer2_is).finalize returned
  simp only [to_slice_length] at first second
  exact first.and_then second

/-! ## The tweakable hashes -/

/-- **`new` counts the block of `pk_seed`.** -/
theorem new_counted {hashing : engine.HashEngine} {pkSeed : Array Std.U8 16#usize} {hashes : tweakable.TweakableHash}
    (returned : tweakable.TweakableHash.new hashing pkSeed = ok hashes) :
    Counted hashing hashes.hashing seedBlock := by
  unfold tweakable.TweakableHash.new at returned
  simp only [lift, bind_ok] at returned
  obtain ⟨block, _, returned⟩ := first_part returned
  obtain ⟨⟨hashing1, state⟩, state_is, returned⟩ := first_part returned
  simp only [uncurry_apply_pair, Result.ok.injEq] at returned
  subst returned
  exact compress_block_counted state_is

theorem hash_one_block_counted {hashes : tweakable.TweakableHash} {block : Array Std.U8 64#usize}
    {answer : Array Std.U8 16#usize × tweakable.TweakableHash}
    (returned : tweakable.TweakableHash.hash_one_block hashes block = ok answer) :
    Counted hashes.hashing answer.2.hashing 1 := by
  unfold tweakable.TweakableHash.hash_one_block at returned
  obtain ⟨⟨output, hashing1⟩, output_is, returned⟩ := first_part returned
  simp only [uncurry_apply_pair, Result.ok.injEq] at returned
  subst returned
  exact hash_block_from_state_counted output_is

/-- **`node_hash` counts one node.** -/
theorem node_hash_counted {hashes : tweakable.TweakableHash} {tweak : address.Address}
    {left right : Array Std.U8 16#usize} {answer : Array Std.U8 16#usize × tweakable.TweakableHash}
    (returned : tweakable.TweakableHash.node_hash hashes tweak left right = ok answer) :
    Counted hashes.hashing answer.2.hashing nodeBlocks := by
  unfold tweakable.TweakableHash.node_hash at returned
  obtain ⟨block, _, returned⟩ := first_part returned
  exact hash_one_block_counted returned

/-- **`grind_hash` counts the block of `H_grind`.** -/
theorem grind_hash_counted {hashes : tweakable.TweakableHash} {tweak : address.Address}
    {digest : Array Std.U8 32#usize} {counter : Std.U16} {answer : Array Std.U8 16#usize × tweakable.TweakableHash}
    (returned : tweakable.TweakableHash.grind_hash hashes tweak digest counter = ok answer) :
    Counted hashes.hashing answer.2.hashing grindBlocks := by
  unfold tweakable.TweakableHash.grind_hash at returned
  obtain ⟨block, _, returned⟩ := first_part returned
  exact hash_one_block_counted returned

/-- **`hash_blocks` counts the blocks it is given.** -/
theorem hash_blocks_counted {hashes : tweakable.TweakableHash} {blocks : Slice (Array Std.U8 64#usize)}
    {outputs : Slice (Array Std.U8 16#usize)} {answer : tweakable.TweakableHash × Slice (Array Std.U8 16#usize)}
    (returned : tweakable.TweakableHash.hash_blocks hashes blocks outputs = ok answer) :
    Counted hashes.hashing answer.1.hashing blocks.length := by
  unfold tweakable.TweakableHash.hash_blocks at returned
  obtain ⟨⟨hashing1, hashed⟩, hashed_is, returned⟩ := first_part returned
  simp only [uncurry_apply_pair, Result.ok.injEq] at returned
  subst returned
  exact hash_from_state_counted hashed_is

/-- **`compress_values` counts the blocks after that of `pk_seed`.** -/
theorem compress_values_counted {hashes : tweakable.TweakableHash} {tweak : address.Address} {input : Slice Std.U8}
    {answer : Array Std.U8 16#usize × tweakable.TweakableHash}
    (returned : tweakable.TweakableHash.compress_values hashes tweak input = ok answer) :
    Counted hashes.hashing answer.2.hashing (tweakableBlocks input.length) := by
  unfold tweakable.TweakableHash.compress_values tweakable.SEED_BLOCK_SIZE_BYTES address.Address.as_bytes at returned
  simp only [lift, bind_ok] at returned
  obtain ⟨stream, stream_is, returned⟩ := first_part returned
  obtain ⟨⟨stream1, hashing1⟩, stream1_is, returned⟩ := first_part returned
  simp only [uncurry_apply_pair] at returned
  obtain ⟨⟨stream2, hashing2⟩, stream2_is, returned⟩ := first_part returned
  simp only [uncurry_apply_pair] at returned
  obtain ⟨⟨digest, hashing3⟩, digest_is, returned⟩ := first_part returned
  simp only [uncurry_apply_pair] at returned
  obtain ⟨output, _, returned⟩ := first_part returned
  rw [Result.ok.injEq] at returned
  subst returned
  have counted := (((resume_streamed 1 hashes.hashing stream_is).update stream1_is).update stream2_is).finalize
    digest_is
  rw [to_slice_length] at counted
  exact counted

end ShrincsProofs.Rust.StreamCounts
