/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

The digest a stateful signature signs (`src/message_digest.rs`), as Aeneas translated it: `H_msg_sf` of the BIP on
the message bound to the context and to the other root of the key.
-/
import ShrincsProofs.Spec.Verify
import ShrincsProofs.Rust.Addresses
import ShrincsProofs.Rust.Sha256Stream

open Aeneas Aeneas.Std Result
open ShrincsProofs.Spec ShrincsProofs.Spec.Sha256 ShrincsProofs.Rust.Copies ShrincsProofs.Rust.Sha256
open ShrincsProofs.Rust.Sha256Stream ShrincsProofs.Rust.Addresses

namespace ShrincsProofs.Rust.MessageDigest

open bitcoin2050_shrincs

/-! ## The bound message -/

/-- A context of at most 255 bytes, and no other. -/
theorem context_new_spec (bytes : Slice Std.U8) :
    message_digest.Context.new bytes ⦃ result =>
      if bytes.length ≤ 255 then
        ∃ context, result = some context ∧ context.bytes = bytes ∧ context.length_byte.val = bytes.length
      else result = none ⦄ := by
  have limit : params.MAX_CONTEXT_SIZE_BYTES.val = 255 := by simp [params.MAX_CONTEXT_SIZE_BYTES]
  have length_is : (Slice.len bytes).val = bytes.length := by simp
  unfold message_digest.Context.new
  dsimp only
  split
  · rename_i too_long
    have : 255 < bytes.length := by
      have : params.MAX_CONTEXT_SIZE_BYTES.val < (Slice.len bytes).val := too_long
      omega
    rw [WP.spec_ok, ite_eq_right (by omega)]
  · rename_i short_enough
    have : bytes.length ≤ 255 := by
      have : ¬ params.MAX_CONTEXT_SIZE_BYTES.val < (Slice.len bytes).val := short_enough
      omega
    simp only [lift, bind_ok, WP.spec_ok]
    rw [ite_eq_left this]
    refine ⟨_, rfl, rfl, ?_⟩
    dsimp only
    rw [UScalar.cast_val_eq, length_is]
    exact Nat.mod_eq_of_lt (show bytes.length < 256 by omega)

/-- The bytes of a bound message, in hashing order. -/
def boundValues (bound : message_digest.BoundMessage) : List Nat :=
  byteValues bound.header.val ++ byteValues bound.context.val ++ byteValues bound.bound_root.val
    ++ byteValues bound.message.val

theorem bound_new_spec (context : message_digest.Context) (boundRoot : Array Std.U8 16#usize) (message : Slice Std.U8)
    (context_length : context.length_byte.val = context.bytes.length) :
    message_digest.BoundMessage.new context boundRoot message ⦃ result =>
      boundValues result = bigEndian 1 0 ++ bigEndian 1 context.bytes.length ++ byteValues context.bytes.val
        ++ byteValues boundRoot.val ++ byteValues message.val ⦄ := by
  unfold message_digest.BoundMessage.new
  simp only [WP.spec_ok, boundValues]
  have header : byteValues (Array.make 2#usize [message_digest.PURE_SIGNATURE_DOMAIN_BYTE, context.length_byte]).val
      = bigEndian 1 0 ++ bigEndian 1 context.bytes.length := by
    have small : context.length_byte.val < 256 := by scalar_tac
    simp [byteValues, message_digest.PURE_SIGNATURE_DOMAIN_BYTE, bigEndian, List.range, List.range.loop,
      ← context_length, Nat.mod_eq_of_lt small]
  rw [header]

theorem absorb_into_spec (bound : message_digest.BoundMessage) (stream : sha256_stream.Sha256Stream)
    (hashing : engine.HashEngine) (before : List Nat) (absorbed : Absorbed stream before) :
    message_digest.BoundMessage.absorb_into bound stream hashing ⦃ result =>
      Absorbed result.1 (before ++ boundValues bound) ⦄ := by
  unfold message_digest.BoundMessage.absorb_into
  simp only [lift, bind_ok]
  apply WP.spec_bind (update_spec stream hashing _ _ absorbed)
  rintro ⟨stream1, hashing1⟩ absorbed1
  simp only [uncurry_apply_pair]
  apply WP.spec_bind (update_spec stream1 hashing1 _ _ absorbed1)
  rintro ⟨stream2, hashing2⟩ absorbed2
  simp only [uncurry_apply_pair]
  apply WP.spec_bind (update_spec stream2 hashing2 _ _ absorbed2)
  rintro ⟨stream3, hashing3⟩ absorbed3
  simp only [uncurry_apply_pair]
  apply WP.spec_mono (update_spec stream3 hashing3 _ _ absorbed3)
  rintro ⟨stream4, hashing4⟩ absorbed4
  dsimp only at absorbed4 ⊢
  simpa only [to_slice_values, boundValues, List.append_assoc] using absorbed4

/-! ## The position of a leaf -/

/-- The nine bytes `leaf` of `H_msg_sf`: the height, then the index. -/
def leafPosition (height index : Nat) : List Nat := bigEndian 1 height ++ bigEndian 8 index

theorem encode_leaf_position_spec (height : Std.U8) (index : Std.U32) :
    message_digest.encode_leaf_position height index ⦃ position =>
      byteValues position.val = leafPosition height.val index.val ⦄ := by
  have size : message_digest.LEAF_POSITION_SIZE_BYTES.val = 9 := by simp [message_digest.LEAF_POSITION_SIZE_BYTES]
  obtain ⟨started, started_is, started_values⟩ := value_of_spec
    (Array.update_spec (Array.repeat 9#usize 0#u8) 0#usize height (by simp))
  have started_bytes : byteValues started.val = bigEndian 1 height.val ++ List.replicate 8 0 := by
    rw [started_values]
    simp [byteValues, Array.repeat, bigEndian, List.replicate, List.range, List.range.loop]
  obtain ⟨⟨lent, back⟩, lent_is, lent_length, written⟩ := value_of_spec (write_after started
    1#usize message_digest.LEAF_POSITION_SIZE_BYTES _ _ started_bytes (by simp [bigEndian_length]) (by simp [size])
    (by simp [size]))
  have wide : (core.convert.num.FromU64U32.from index).val = index.val := by simp
  have index_length : (Array.to_slice (core.num.U64.to_be_bytes (core.convert.num.FromU64U32.from index))).length = 8 := by
    simp [Array.to_slice]
  have with_index := written (Array.to_slice (core.num.U64.to_be_bytes (core.convert.num.FromU64U32.from index)))
    (by rw [index_length]; simp [size])
  rw [to_slice_values, u64_bytes, wide] at with_index
  dsimp only at *
  have copy := copy_same_length lent (Array.to_slice (core.num.U64.to_be_bytes (core.convert.num.FromU64U32.from index)))
    (by rw [index_length, lent_length]; simp [size])
  unfold message_digest.encode_leaf_position
  simp only [lift, bind_ok, uncurry_apply_pair, started_is, lent_is, copy, WP.spec_ok]
  rw [with_index, leafPosition]
  simp [size]

/-! ## The digest -/

/-- `R + pk_seed`. -/
def keyStart (key : message_digest.DigestKey) : List Nat :=
  byteValues key.randomizer.val ++ byteValues key.public_seed.val

theorem stream_of_the_key_spec (hashing : engine.HashEngine) (key : message_digest.DigestKey) :
    message_digest.stream_of_the_key hashing key ⦃ result => Absorbed result.1 (keyStart key) ⦄ := by
  unfold message_digest.stream_of_the_key
  apply WP.spec_bind new_spec
  intro stream absorbed
  simp only [lift, bind_ok]
  apply WP.spec_bind (update_spec stream hashing _ _ absorbed)
  rintro ⟨stream1, hashing1⟩ absorbed1
  simp only [uncurry_apply_pair]
  apply WP.spec_mono (update_spec stream1 hashing1 _ _ absorbed1)
  rintro ⟨stream2, hashing2⟩ absorbed2
  dsimp only at absorbed2 ⊢
  simpa only [to_slice_values, keyStart, List.nil_append] using absorbed2

theorem hash_value_length (value : Array Std.U8 16#usize) : (byteValues value.val).length = 16 := by
  rw [byteValues_length]; exact value.property

/-- **`stateful_message_digest` is `H_msg_sf` of the BIP**, for every message whose hash FIPS 180-4 allows. -/
theorem stateful_message_digest_spec (hashing : engine.HashEngine) (key : message_digest.DigestKey)
    (position : Array Std.U8 9#usize) (message : message_digest.BoundMessage) (height index : Nat)
    (position_is : byteValues position.val = leafPosition height index)
    (allowed : 57 + (boundValues message).length < 2 ^ 61) :
    message_digest.stateful_message_digest hashing key position message ⦃ result =>
      byteValues result.1.val = statefulMessageDigest (byteValues key.randomizer.val)
        (byteValues key.public_seed.val) (byteValues key.root.val) height index (boundValues message) ⦄ := by
  have start_length : (keyStart key).length = 32 := by
    rw [keyStart, List.length_append, hash_value_length, hash_value_length]
  have position_length : (leafPosition height index).length = 9 := by
    simp [leafPosition, bigEndian_length]
  unfold message_digest.stateful_message_digest
  apply WP.spec_bind (stream_of_the_key_spec hashing key)
  rintro ⟨inner0, hashing1⟩ inner0_is
  simp only [uncurry_apply_pair, lift, bind_ok]
  apply WP.spec_bind (update_spec inner0 hashing1 _ _ inner0_is)
  rintro ⟨inner1, hashing2⟩ inner1_is
  simp only [uncurry_apply_pair]
  apply WP.spec_bind (update_spec inner1 hashing2 _ _ inner1_is)
  rintro ⟨inner2, hashing3⟩ inner2_is
  simp only [uncurry_apply_pair]
  apply WP.spec_bind (absorb_into_spec message inner2 hashing3 _ inner2_is)
  rintro ⟨inner3, hashing4⟩ inner3_is
  simp only [uncurry_apply_pair]
  dsimp only at inner3_is
  rw [to_slice_values, to_slice_values, position_is] at inner3_is
  apply WP.spec_bind (finalize_spec inner3 hashing4 _ inner3_is
    (by rw [List.length_append, List.length_append, List.length_append, start_length, hash_value_length,
          position_length]; omega))
  rintro ⟨inner, hashing5⟩ inner_is
  simp only [uncurry_apply_pair]
  dsimp only at inner_is
  apply WP.spec_bind (stream_of_the_key_spec hashing5 key)
  rintro ⟨outer0, hashing6⟩ outer0_is
  simp only [uncurry_apply_pair]
  apply WP.spec_bind (update_spec outer0 hashing6 _ _ outer0_is)
  rintro ⟨outer1, hashing7⟩ outer1_is
  simp only [uncurry_apply_pair]
  apply WP.spec_bind (update_spec outer1 hashing7 _ _ outer1_is)
  rintro ⟨outer2, hashing8⟩ outer2_is
  simp only [uncurry_apply_pair]
  dsimp only at outer2_is
  rw [to_slice_values, to_slice_values, position_is, inner_is] at outer2_is
  apply WP.spec_mono (finalize_spec outer2 hashing8 _ outer2_is
    (by
      have digest_length : (sha256 (keyStart key ++ byteValues key.root.val ++ leafPosition height index
          ++ boundValues message)).length = 32 := by
        rw [← inner_is, byteValues_length]; exact inner.property
      rw [List.length_append, List.length_append, start_length, digest_length, position_length]; norm_num))
  rintro ⟨digest, hashing9⟩ digest_is
  dsimp only at digest_is ⊢
  rw [digest_is]
  simp only [statefulMessageDigest, keyStart, leafPosition, List.append_assoc]

end ShrincsProofs.Rust.MessageDigest
