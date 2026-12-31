/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

The tweakable hashes of the Rust crate (`src/tweakable.rs`, with the portable engine of `src/engine.rs`), as
Aeneas translated them. The first block, `pk_seed` and its zeros, is absorbed once; `F`, `H` and `H_grind`
then take one more block, padded beforehand, and `T_sf` several.
-/
import ShrincsProofs.Spec.Hashes
import ShrincsProofs.Rust.Addresses
import ShrincsProofs.Rust.Sha256Stream

open Aeneas Aeneas.Std Result
open ShrincsProofs.Spec ShrincsProofs.Spec.Sha256 ShrincsProofs.Rust.Copies ShrincsProofs.Rust.Sha256
open ShrincsProofs.Rust.Addresses

namespace ShrincsProofs.Rust.TweakableHashes

open bitcoin2050_shrincs

/-! ## One more block after the seed -/

/-- The last block of a message whose length before it is 64 bytes, and whose last bytes are `tail`
(section 5.1.1). -/
def paddedTail (tail : List Nat) : List Nat :=
  tail ++ [0x80] ++ List.replicate (55 - tail.length) 0 ++ bigEndian 8 (8 * (64 + tail.length))

theorem paddedTail_length (tail : List Nat) (short : tail.length ≤ 55) : (paddedTail tail).length = 64 := by
  simp only [paddedTail, List.length_append, List.length_replicate, bigEndian_length, List.length_cons,
    List.length_nil]
  omega

/-- The hash of a first block and a short tail is one more compression. -/
theorem sha256_of_two_blocks (first tail : List Nat) (whole : first.length = 64) (short : tail.length ≤ 55) :
    sha256 (first ++ tail)
      = digestBytes (compress (hashBlocks initialHash first) (blockWords (paddedTail tail))) := by
  have padded : pad (first ++ tail) = first ++ paddedTail tail := by
    have zeros_count : (119 - (first ++ tail).length % 64) % 64 = 55 - tail.length := by
      rw [List.length_append]; omega
    rw [pad, zeros_count, List.length_append, whole, paddedTail]
    simp only [List.append_assoc]
  rw [sha256, padded, hashBlocks_append initialHash first _ (by omega),
    hashBlocks_block _ _ (paddedTail_length tail short)]

/-! ## The first sixteen bytes of a digest -/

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

theorem truncate_digest_spec (digest : Array Std.U8 32#usize) :
    engine.truncate_digest digest ⦃ output =>
      byteValues output.val = (byteValues digest.val).take 16 ⦄ := by
  have size := hash_size
  unfold engine.truncate_digest
  obtain ⟨range, range_is, range_values⟩ := value_of_spec (read_prefix digest params.HASH_SIZE_BYTES (by simp [size]))
  have digest_length : (byteValues digest.val).length = 32 := by rw [byteValues_length]; simp
  have range_length : range.length = 16 := by
    have : (byteValues range.val).length = 16 := by rw [range_values, List.length_take, digest_length, size]; rfl
    rwa [byteValues_length] at this
  have copied := copy_same_length (Array.to_slice (Array.repeat 16#usize 0#u8)) range (by simp [Array.to_slice, range_length])
  simp only [lift, Array.to_slice_mut, bind_ok, uncurry_apply_pair, range_is, copied, WP.spec_ok]
  rw [Array.from_slice_val _ _ (by simpa using range_length), range_values, size]

/-! ## The blocks: a padding prepared beforehand, then the bytes written over its zeros -/

theorem copy_into_spec (block : Array Std.U8 64#usize) (offset : Std.Usize) (bytes : Slice Std.U8)
    (inside : offset.val + bytes.length ≤ 64) :
    tweakable.copy_into block offset bytes ⦃ result =>
      byteValues result.val = (byteValues block.val).take offset.val ++ byteValues bytes.val
        ++ (byteValues block.val).drop (offset.val + bytes.length) ⦄ := by
  unfold tweakable.copy_into
  obtain ⟨stop, stop_is, stop_value⟩ := value_of_spec (Usize.add_spec (x := offset) (y := Slice.len bytes)
    (by simp; scalar_tac))
  have stop_at : stop.val = offset.val + bytes.length := by simpa using stop_value
  obtain ⟨⟨lent, giveBack⟩, lent_is, lent_length, written⟩ := value_of_spec (write_range block offset stop
    (by omega) (by simp; omega))
  have written_now := written bytes (by omega)
  dsimp only at lent_length written_now
  have copied := copy_same_length lent bytes (by omega)
  simp only [stop_is, bind_ok, uncurry_apply_pair, lent_is, copied, WP.spec_ok]
  rw [written_now, stop_at]

/-- A padding whose tail of `length` bytes is still zero. -/
def templateValues (length : Nat) : List Nat := paddedTail (List.replicate length 0)

/-- What the loop that writes the length field keeps true. -/
def TemplateInvariant (length : Nat) (field : List Nat) (current : Array Std.U8 64#usize × Std.Usize) : Prop :=
  let (block, position) := current
  position.val ≤ 8 ∧
  byteValues block.val = (List.replicate length 0 ++ [0x80] ++ List.replicate (55 - length) 0
    ++ field.take position.val) ++ List.replicate (8 - position.val) 0

theorem template_spec (length : Std.Usize) (short : length.val ≤ 55) :
    tweakable.one_block_template length ⦃ block => byteValues block.val = templateValues length.val ⦄ := by
  have block_size : params.SHA256_BLOCK_SIZE_BYTES.val = 64 := by simp [params.SHA256_BLOCK_SIZE_BYTES]
  unfold tweakable.one_block_template
  obtain ⟨started, started_is, started_values⟩ := value_of_spec (update_after (Array.repeat 64#usize 0#u8) length 128#u8
    (List.replicate length.val 0) (List.replicate (64 - length.val) 0)
    (by
      have split : 64 = length.val + (64 - length.val) := by omega
      simp only [byteValues, Array.repeat_val, List.map_replicate]
      conv_lhs => rw [show (64#usize : Std.Usize).val = length.val + (64 - length.val) by simp; omega]
      rw [List.replicate_add]; rfl)
    (by simp) (by simp; omega))
  simp only [lift, bind_ok, started_is]
  step as ⟨ total, total_is ⟩
  step as ⟨ bits, bits_is ⟩
  have field_values : byteValues (core.num.U64.to_be_bytes (UScalar.cast .U64 bits)).val
      = bigEndian 8 (8 * (64 + length.val)) := by
    rw [u64_bytes]
    congr 1
    have small : bits.val < 2 ^ 64 := by omega
    rw [UScalar.cast_val_eq]
    simp
    omega
  set field := core.num.U64.to_be_bytes (UScalar.cast .U64 bits) with field_is
  have field_length : (byteValues field.val).length = 8 := by rw [byteValues_length]; simp
  unfold tweakable.one_block_template_loop
  apply loop.spec_decr_nat (fun current => 8 - current.2.val) (TemplateInvariant length.val (byteValues field.val))
  · rintro ⟨block, position⟩ ⟨position_low, block_is⟩
    unfold tweakable.one_block_template_loop.body
    dsimp only at position_low block_is ⊢
    simp only [lift, bind_ok]
    split
    · rename_i more
      have inside : position.val < 8 := by
        have : (Array.to_slice field).length = 8 := by simp [Array.to_slice]
        scalar_tac
      obtain ⟨value, value_read, value_is⟩ := value_of_spec (Array.index_usize_spec field position (by simp; omega))
      simp only [value_read, bind_ok]
      have slice_length : (Slice.len (Array.to_slice field)).val = 8 := by simp [Array.to_slice]
      step as ⟨ fieldStart, fieldStart_is ⟩
      step as ⟨ place, place_is ⟩
      have place_value : place.val = 56 + position.val := by omega
      obtain ⟨next, next_is, next_values⟩ := value_of_spec (update_after block place value _ _ block_is
        (by simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil, List.length_take,
              field_length]; omega)
        (by simp; omega))
      simp only [next_is, bind_ok]
      step as ⟨ nextPosition, nextPosition_is ⟩
      have one_more : (byteValues field.val).take nextPosition.val
          = (byteValues field.val).take position.val ++ [value.val] := by
        rw [nextPosition_is, List.take_add_one, value_is]
        simp [byteValues, show position.val < 8 by omega]
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [next_values, one_more, List.drop_replicate]
      simp only [List.append_assoc]
      congr 6; omega
    · rename_i no_more
      have finished : position.val = 8 := by
        have : (Array.to_slice field).length = 8 := by simp [Array.to_slice]
        scalar_tac
      simp only [WP.spec_ok]
      rw [block_is, finished, List.take_of_length_le (by omega), field_values, templateValues, paddedTail,
        List.length_replicate]
      simp
  · refine ⟨by simp, ?_⟩
    have zeros_left : List.replicate (64 - length.val - 1) 0
        = List.replicate (55 - length.val) 0 ++ List.replicate 8 (0 : Nat) := by
      rw [← List.replicate_add]; congr 1; omega
    rw [started_values, List.drop_replicate, zeros_left]
    simp

/-- After its zeros, a template is the padding alone. -/
theorem template_padding (tail : List Nat) :
    tail ++ (templateValues tail.length).drop tail.length = paddedTail tail := by
  rw [templateValues, paddedTail, paddedTail, List.length_replicate]
  simp only [List.append_assoc]
  rw [List.drop_append, List.length_replicate, Nat.sub_self, List.drop_zero,
    List.drop_of_length_le (by rw [List.length_replicate]), List.nil_append]

theorem templateValues_length (length : Nat) (short : length ≤ 55) : (templateValues length).length = 64 :=
  paddedTail_length _ (by rw [List.length_replicate]; exact short)

theorem addressValues_length (tweak : address.Address) : (addressValues tweak).length = 22 := by
  rw [addressValues, byteValues_length]; simp

theorem byteValues_array_length {length : Std.Usize} (values : Array Std.U8 length) :
    (byteValues values.val).length = length.val := by rw [byteValues_length]; simp

theorem address_size : params.ADDRESS_SIZE_BYTES.val = 22 := by simp [params.ADDRESS_SIZE_BYTES]

/-- Bytes written over the zeros of a template, right after those already there. -/
theorem copy_next (block : Array Std.U8 64#usize) (offset : Std.Usize) (bytes : Slice Std.U8)
    (written template : List Nat) (block_is : byteValues block.val = written ++ template.drop written.length)
    (at_the_end : written.length = offset.val) (inside : offset.val + bytes.length ≤ 64) :
    tweakable.copy_into block offset bytes ⦃ result =>
      byteValues result.val = (written ++ byteValues bytes.val)
        ++ template.drop (written ++ byteValues bytes.val).length ⦄ := by
  apply WP.spec_mono (copy_into_spec block offset bytes inside)
  intro result result_is
  have bytes_length : (byteValues bytes.val).length = bytes.length := byteValues_length bytes.val
  rw [result_is, block_is, ← at_the_end, List.take_left, List.drop_append, List.drop_of_length_le (by omega),
    List.nil_append, List.drop_drop, List.length_append, bytes_length]
  congr 2; omega

/-- Zeros of a template left as they are. -/
theorem template_zeros (length first count : Nat) (inside : first + count ≤ length) :
    (templateValues length).drop first = List.replicate count 0 ++ (templateValues length).drop (first + count) := by
  rw [templateValues, paddedTail, List.length_replicate]
  simp only [List.append_assoc]
  rw [List.drop_append_of_le_length (by rw [List.length_replicate]; omega),
    List.drop_append_of_le_length (by rw [List.length_replicate]; omega), List.drop_replicate, List.drop_replicate]
  have cut : List.replicate (length - first) 0
      = List.replicate count 0 ++ List.replicate (length - (first + count)) (0 : Nat) := by
    rw [← List.replicate_add]; congr 1; omega
  rw [cut, List.append_assoc]

theorem one_value_template_spec :
    tweakable.ONE_VALUE_BLOCK_TEMPLATE ⦃ block => byteValues block.val = templateValues 38 ⦄ := by
  have address_bytes := address_size
  have hash_bytes := hash_size
  unfold tweakable.ONE_VALUE_BLOCK_TEMPLATE tweakable.ONE_VALUE_TAIL_BYTES
  step as ⟨ tail, tail_is ⟩
  have tail_value : tail.val = 38 := by omega
  apply WP.spec_mono (template_spec tail (by omega))
  intro block block_is
  rw [block_is, tail_value]

theorem two_values_template_spec :
    tweakable.TWO_VALUES_BLOCK_TEMPLATE ⦃ block => byteValues block.val = templateValues 54 ⦄ := by
  have address_bytes := address_size
  have hash_bytes := hash_size
  unfold tweakable.TWO_VALUES_BLOCK_TEMPLATE tweakable.TWO_VALUES_TAIL_BYTES
  step as ⟨ both, both_is ⟩
  step as ⟨ tail, tail_is ⟩
  have tail_value : tail.val = 54 := by omega
  apply WP.spec_mono (template_spec tail (by omega))
  intro block block_is
  rw [block_is, tail_value]

theorem grind_tail_spec : tweakable.GRIND_TAIL_BYTES ⦃ tail => tail.val = 52 ⦄ := by
  have kept : tweakable.GRIND_ADDRESS_SIZE_BYTES.val = 10 := by simp [tweakable.GRIND_ADDRESS_SIZE_BYTES]
  have digest_bytes : params.SHA256_DIGEST_SIZE_BYTES.val = 32 := by simp [params.SHA256_DIGEST_SIZE_BYTES]
  have alignment : tweakable.GRIND_COUNTER_ALIGNMENT_BYTES.val = 8 := by simp [tweakable.GRIND_COUNTER_ALIGNMENT_BYTES]
  have counter_bytes : tweakable.GRIND_COUNTER_SIZE_BYTES.val = 2 := by simp [tweakable.GRIND_COUNTER_SIZE_BYTES]
  unfold tweakable.GRIND_TAIL_BYTES
  step as ⟨ before, before_is ⟩
  step as ⟨ aligned, aligned_is ⟩
  step as ⟨ tail, tail_is ⟩
  omega

theorem grind_template_spec :
    tweakable.GRIND_BLOCK_TEMPLATE ⦃ block => byteValues block.val = templateValues 52 ⦄ := by
  unfold tweakable.GRIND_BLOCK_TEMPLATE
  apply WP.spec_bind grind_tail_spec
  intro tail tail_value
  apply WP.spec_mono (template_spec tail (by omega))
  intro block block_is
  rw [block_is, tail_value]

/-- The block of `F`: the address, the value, the padding. -/
theorem f_block_spec (tweak : address.Address) (input : Array Std.U8 16#usize) :
    tweakable.f_block tweak input ⦃ block =>
      byteValues block.val = paddedTail (addressValues tweak ++ byteValues input.val) ⦄ := by
  have tweak_length := addressValues_length tweak
  have input_length := byteValues_array_length input
  have value_offset : tweakable.F_VALUE_OFFSET.val = 22 := by simp [tweakable.F_VALUE_OFFSET, address_size]
  unfold tweakable.f_block address.Address.as_bytes
  apply WP.spec_bind one_value_template_spec
  intro template template_is
  simp only [lift, bind_ok]
  apply WP.spec_bind (copy_next template 0#usize _ [] (templateValues 38) (by rw [template_is]; rfl) rfl
    (by simp [Array.to_slice]))
  intro with_tweak with_tweak_is
  rw [to_slice_values, List.nil_append] at with_tweak_is
  apply WP.spec_mono (copy_next with_tweak tweakable.F_VALUE_OFFSET _ _ _ with_tweak_is
    (by rw [value_offset]; exact tweak_length) (by simp [Array.to_slice, value_offset]))
  intro block block_is
  have tail_length : (addressValues tweak ++ byteValues input.val).length = 38 := by
    rw [List.length_append, tweak_length, input_length]; rfl
  rw [block_is, to_slice_values, ← template_padding]
  change (addressValues tweak ++ byteValues input.val) ++ _ = (addressValues tweak ++ byteValues input.val) ++ _
  rw [tail_length]
  congr 2

/-- The block of `H`: the address, the left child, the right child, the padding. -/
theorem h_block_spec (tweak : address.Address) (left right : Array Std.U8 16#usize) :
    tweakable.h_block tweak left right ⦃ block =>
      byteValues block.val
        = paddedTail (addressValues tweak ++ (byteValues left.val ++ byteValues right.val)) ⦄ := by
  have tweak_length := addressValues_length tweak
  have left_length := byteValues_array_length left
  have right_length := byteValues_array_length right
  have address_bytes := address_size
  have hash_bytes := hash_size
  unfold tweakable.h_block address.Address.as_bytes
  apply WP.spec_bind two_values_template_spec
  intro template template_is
  simp only [lift, bind_ok]
  apply WP.spec_bind (copy_next template 0#usize _ [] (templateValues 54) (by rw [template_is]; rfl) rfl
    (by simp [Array.to_slice]))
  intro with_tweak with_tweak_is
  rw [to_slice_values, List.nil_append] at with_tweak_is
  apply WP.spec_bind (copy_next with_tweak params.ADDRESS_SIZE_BYTES _ _ _ with_tweak_is
    (by rw [address_bytes]; exact tweak_length) (by simp [Array.to_slice, address_bytes]))
  intro with_left with_left_is
  rw [to_slice_values] at with_left_is
  step as ⟨ rightOffset, rightOffset_is ⟩
  have both_length : (addressValues tweak ++ byteValues left.val).length = 38 := by
    rw [List.length_append, tweak_length, left_length]; rfl
  apply WP.spec_mono (copy_next with_left rightOffset _ _ _ with_left_is (by unfold addressValues at *; omega)
    (by simp [Array.to_slice]; omega))
  intro block block_is
  have tail_length : ((addressValues tweak ++ byteValues left.val) ++ byteValues right.val).length = 54 := by
    rw [List.length_append, both_length, right_length]; rfl
  rw [block_is, to_slice_values, ← List.append_assoc, ← template_padding]
  change ((addressValues tweak ++ byteValues left.val) ++ byteValues right.val) ++ _
    = ((addressValues tweak ++ byteValues left.val) ++ byteValues right.val) ++ _
  rw [tail_length]
  congr 2

/-- What `H_grind` hashes after the seed: the first 10 bytes of the address, the digest, 8 zeros, the counter. -/
def grindTail (tweak digest : List Nat) (counter : Nat) : List Nat :=
  tweak.take 10 ++ digest ++ zeros 8 ++ bigEndian 2 counter

/-- The block of `H_grind`. -/
theorem grind_block_spec (tweak : address.Address) (digest : Array Std.U8 32#usize) (counter : Std.U16) :
    tweakable.grind_block tweak digest counter ⦃ block =>
      byteValues block.val = paddedTail (grindTail (addressValues tweak) (byteValues digest.val) counter.val) ⦄ := by
  have tweak_length := addressValues_length tweak
  have digest_length := byteValues_array_length digest
  have kept : tweakable.GRIND_ADDRESS_SIZE_BYTES.val = 10 := by simp [tweakable.GRIND_ADDRESS_SIZE_BYTES]
  have counter_bytes : tweakable.GRIND_COUNTER_SIZE_BYTES.val = 2 := by simp [tweakable.GRIND_COUNTER_SIZE_BYTES]
  unfold tweakable.grind_block address.Address.as_bytes
  apply WP.spec_bind grind_template_spec
  intro template template_is
  simp only [bind_ok]
  obtain ⟨start, start_is, start_values⟩ := value_of_spec (read_prefix tweak.bytes tweakable.GRIND_ADDRESS_SIZE_BYTES
    (by simp [kept]))
  have start_value : byteValues start.val = (addressValues tweak).take 10 := by rw [start_values, kept]; rfl
  have start_length : start.length = 10 := by
    have : (byteValues start.val).length = 10 := by rw [start_value, List.length_take, tweak_length]; rfl
    rwa [byteValues_length] at this
  simp only [lift, start_is, bind_ok]
  apply WP.spec_bind (copy_next template 0#usize start [] (templateValues 52) (by rw [template_is]; rfl) rfl
    (by simp [start_length]))
  intro with_start with_start_is
  rw [start_value, List.nil_append] at with_start_is
  have written_length : ((addressValues tweak).take 10).length = 10 := by rw [List.length_take, tweak_length]; rfl
  apply WP.spec_bind (copy_next with_start tweakable.GRIND_ADDRESS_SIZE_BYTES _ _ _ with_start_is
    (by rw [kept]; exact written_length) (by simp [Array.to_slice, kept]))
  intro with_digest with_digest_is
  have both_length : ((addressValues tweak).take 10 ++ byteValues digest.val).length = 42 := by
    rw [List.length_append, written_length, digest_length]; rfl
  rw [to_slice_values, both_length, template_zeros 52 42 8 (by omega), ← List.append_assoc] at with_digest_is
  have with_zeros_length : ((addressValues tweak).take 10 ++ byteValues digest.val ++ List.replicate 8 0).length = 50 := by
    rw [List.length_append, both_length, List.length_replicate]
  apply WP.spec_bind grind_tail_spec
  intro tail tail_value
  step as ⟨ counterOffset, counterOffset_is ⟩
  apply WP.spec_mono (copy_next with_digest counterOffset _ _ (templateValues 52)
    (by rw [with_digest_is, with_zeros_length]) (by omega) (by simp [Array.to_slice]; omega))
  intro block block_is
  have tail_length : (grindTail (addressValues tweak) (byteValues digest.val) counter.val).length = 52 := by
    rw [grindTail, List.length_append, zeros, with_zeros_length, bigEndian_length]
  rw [block_is, to_slice_values, u16_bytes, ← template_padding]
  change grindTail (addressValues tweak) (byteValues digest.val) counter.val ++ _
    = grindTail (addressValues tweak) (byteValues digest.val) counter.val ++ _
  rw [tail_length]
  congr 2

/-! ## The hashes of one key -/

/-- The hashes start from the state after `pk_seed` and its zeros. -/
def Seeded (hashes : tweakable.TweakableHash) (pkSeed : List Nat) : Prop :=
  pkSeed.length = 16 ∧ hashWordsOf hashes.seeded_state = hashBlocks initialHash (pkSeed ++ zeros 48)

theorem seed_block_length (pkSeed : List Nat) (seed_length : pkSeed.length = 16) :
    (pkSeed ++ zeros 48).length = 64 := by rw [List.length_append, seed_length, zeros, List.length_replicate]

/-- One more block, compressed into the state of the key. -/
def blockHash (pkSeed block : List Nat) : List Nat :=
  (digestBytes (compress (hashBlocks initialHash (pkSeed ++ zeros 48)) (blockWords block))).take 16

theorem blockHash_of_tail (pkSeed tail : List Nat) (seed_length : pkSeed.length = 16) (short : tail.length ≤ 55) :
    blockHash pkSeed (paddedTail tail) = (sha256 (pkSeed ++ zeros 48 ++ tail)).take 16 := by
  rw [blockHash, sha256_of_two_blocks _ tail (seed_block_length pkSeed seed_length) short]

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

/-- **`new` absorbs `pk_seed` and its zeros.** -/
theorem new_spec (hashing : engine.HashEngine) (pkSeed : Array Std.U8 16#usize) :
    tweakable.TweakableHash.new hashing pkSeed ⦃ hashes => Seeded hashes (byteValues pkSeed.val) ⦄ := by
  have seed_length := byteValues_array_length pkSeed
  unfold tweakable.TweakableHash.new
  simp only [lift, bind_ok]
  apply WP.spec_bind (copy_into_spec (Array.repeat 64#usize 0#u8) 0#usize _ (by simp [Array.to_slice]))
  intro block block_is
  have block_values : byteValues block.val = byteValues pkSeed.val ++ zeros 48 := by
    rw [block_is, to_slice_values]
    simp [Array.to_slice, byteValues, Array.repeat, zeros]
  apply WP.spec_bind (compress_block_of_engine hashing sha256_portable.INITIAL_STATE block)
  rintro ⟨hashingNext, state⟩ state_is
  simp only [uncurry_apply_pair, WP.spec_ok]
  refine ⟨seed_length, ?_⟩
  dsimp only at state_is ⊢
  rw [state_is, Sha256Stream.initial_state, block_values,
    hashBlocks_block _ _ (seed_block_length _ seed_length)]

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

/-- What one more block gives, and the state of the key does not change. -/
theorem hash_one_block_spec (hashes : tweakable.TweakableHash) (block : Array Std.U8 64#usize) (pkSeed : List Nat)
    (seeded : Seeded hashes pkSeed) :
    tweakable.TweakableHash.hash_one_block hashes block ⦃ result =>
      byteValues result.1.val = blockHash pkSeed (byteValues block.val) ∧ Seeded result.2 pkSeed ⦄ := by
  unfold tweakable.TweakableHash.hash_one_block
  apply WP.spec_bind (hash_block_from_state_spec hashes.hashing hashes.seeded_state block)
  rintro ⟨output, hashing⟩ output_is
  simp only [uncurry_apply_pair, WP.spec_ok]
  dsimp only at output_is
  refine ⟨?_, seeded⟩
  rw [output_is, seeded.2, blockHash]

/-- **`node_hash` is `H` of the BIP.** -/
theorem node_hash_spec (hashes : tweakable.TweakableHash) (tweak : address.Address)
    (left right : Array Std.U8 16#usize) (pkSeed : List Nat) (seeded : Seeded hashes pkSeed) :
    tweakable.TweakableHash.node_hash hashes tweak left right ⦃ result =>
      byteValues result.1.val
        = tweakableHash pkSeed (addressValues tweak) (byteValues left.val ++ byteValues right.val) ∧
      Seeded result.2 pkSeed ⦄ := by
  unfold tweakable.TweakableHash.node_hash
  apply WP.spec_bind (h_block_spec tweak left right)
  intro block block_is
  apply WP.spec_mono (hash_one_block_spec hashes block pkSeed seeded)
  rintro ⟨value, after⟩ ⟨value_is, seeded_after⟩
  refine ⟨?_, seeded_after⟩
  dsimp only at value_is ⊢
  rw [value_is, block_is, blockHash_of_tail _ _ seeded.1, tweakableHash]
  · simp only [List.append_assoc]
  · simp only [List.length_append, addressValues_length, byteValues_array_length]
    exact (by decide : 22 + (16 + 16) ≤ 55)

/-- **`grind_hash` is `H_grind` of the BIP.** -/
theorem grind_hash_spec (hashes : tweakable.TweakableHash) (tweak : address.Address)
    (digest : Array Std.U8 32#usize) (counter : Std.U16) (pkSeed : List Nat) (seeded : Seeded hashes pkSeed) :
    tweakable.TweakableHash.grind_hash hashes tweak digest counter ⦃ result =>
      byteValues result.1.val
        = grindHash pkSeed (addressValues tweak) (byteValues digest.val) counter.val ∧
      Seeded result.2 pkSeed ⦄ := by
  unfold tweakable.TweakableHash.grind_hash
  apply WP.spec_bind (grind_block_spec tweak digest counter)
  intro block block_is
  apply WP.spec_mono (hash_one_block_spec hashes block pkSeed seeded)
  rintro ⟨value, after⟩ ⟨value_is, seeded_after⟩
  refine ⟨?_, seeded_after⟩
  dsimp only at value_is ⊢
  rw [value_is, block_is, blockHash_of_tail _ _ seeded.1, grindHash, grindTail]
  · simp only [List.append_assoc]
  · rw [grindTail]
    simp only [List.length_append, List.length_take, addressValues_length, byteValues_array_length, bigEndian_length,
      zeros, List.length_replicate]
    exact (by decide : min 10 22 + 32 + 8 + 2 ≤ 55)

/-- **`compress_values` is `T_sf` of the BIP** (and `T_sl`, `T_k`), for every input whose hash FIPS 180-4 allows. -/
theorem compress_values_spec (hashes : tweakable.TweakableHash) (tweak : address.Address) (input : Slice Std.U8)
    (pkSeed : List Nat) (seeded : Seeded hashes pkSeed) (allowed : 86 + input.length < 2 ^ 61) :
    tweakable.TweakableHash.compress_values hashes tweak input ⦃ result =>
      byteValues result.1.val = tweakableHash pkSeed (addressValues tweak) (byteValues input.val) ∧
      Seeded result.2 pkSeed ⦄ := by
  have tweak_length := addressValues_length tweak
  have seed_length := seed_block_length pkSeed seeded.1
  unfold tweakable.TweakableHash.compress_values tweakable.SEED_BLOCK_SIZE_BYTES address.Address.as_bytes
  simp only [lift, bind_ok]
  apply WP.spec_bind (Sha256Stream.resume_spec hashes.seeded_state _ (pkSeed ++ zeros 48) (by omega) seeded.2
    (by rw [seed_length]; simp [params.SHA256_BLOCK_SIZE_BYTES]))
  intro resumed resumed_is
  apply WP.spec_bind (Sha256Stream.update_spec resumed hashes.hashing _ _ resumed_is)
  rintro ⟨with_tweak, hashing1⟩ with_tweak_is
  simp only [uncurry_apply_pair]
  dsimp only at with_tweak_is
  rw [to_slice_values] at with_tweak_is
  apply WP.spec_bind (Sha256Stream.update_spec with_tweak hashing1 input _ with_tweak_is)
  rintro ⟨with_input, hashing2⟩ with_input_is
  simp only [uncurry_apply_pair]
  dsimp only at with_input_is
  apply WP.spec_bind (Sha256Stream.finalize_spec with_input hashing2 _ with_input_is
    (by
      have input_length := byteValues_length input.val
      have : input.val.length = input.length := rfl
      change (pkSeed ++ zeros 48 ++ addressValues tweak ++ byteValues input.val).length < 2 ^ 61
      rw [List.length_append, List.length_append, seed_length, tweak_length]; omega))
  rintro ⟨digest, hashing3⟩ digest_is
  simp only [uncurry_apply_pair]
  dsimp only at digest_is
  apply WP.spec_bind (truncate_digest_spec digest)
  intro output output_is
  simp only [WP.spec_ok]
  refine ⟨?_, seeded⟩
  rw [output_is, digest_is, tweakableHash]
  rfl

/-! ## Many blocks from the state of the key -/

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

theorem hash_from_state_spec (hashing : engine.HashEngine) (start : Array Std.U32 8#usize)
    (blocks : Slice (Array Std.U8 64#usize)) (outputs : Slice (Array Std.U8 16#usize))
    (same_length : outputs.length = blocks.length) :
    engine.HashEngine.hash_from_state hashing start blocks outputs ⦃ result =>
      FirstHashed (hashWordsOf start) blocks result.2 blocks.length ⦄ := by
  unfold engine.HashEngine.hash_from_state engine.HashEngine.hash_from_state_portable engine.HashEngine.count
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

/-! ## The next step of a chain, in the same block -/

/-- **`set_chain_step` writes another hash index and another value**: the block of the next `F`. -/
theorem set_chain_step_spec (block : Array Std.U8 64#usize) (hashIndex : Std.U32) (value : Array Std.U8 16#usize)
    (tweak before : List Nat) (block_is : byteValues block.val = paddedTail (tweak ++ before))
    (tweak_length : tweak.length = 22) (before_length : before.length = 16) :
    tweakable.set_chain_step block hashIndex value ⦃ result =>
      byteValues result.val = paddedTail (tweak.take 18 ++ bigEndian 4 hashIndex.val ++ byteValues value.val) ⦄ := by
  have value_length := byteValues_array_length value
  have hash_offset : address.HASH_INDEX_OFFSET.val = 18 := by simp [address.HASH_INDEX_OFFSET]
  have value_offset : tweakable.F_VALUE_OFFSET.val = 22 := by simp [tweakable.F_VALUE_OFFSET, address_size]
  have start_length : (tweak.take 18).length = 18 := by rw [List.length_take, tweak_length]; rfl
  have both_length : (tweak ++ before).length = 38 := by rw [List.length_append, tweak_length, before_length]
  -- What follows the value is the padding, the same before and after.
  set padding := [0x80] ++ List.replicate 17 0 ++ bigEndian 8 (8 * (64 + 38)) with padding_is
  have tail_padded : ∀ tail : List Nat, tail.length = 38 → paddedTail tail = tail ++ padding := by
    intro tail tail_length
    rw [paddedTail, tail_length, padding_is]
    simp only [List.append_assoc]
  have block_cut : byteValues block.val = tweak.take 18 ++ (tweak.drop 18 ++ (before ++ padding)) := by
    rw [block_is, tail_padded _ both_length, ← List.append_assoc (tweak.take 18), List.take_append_drop,
      List.append_assoc]
  unfold tweakable.set_chain_step
  simp only [lift, bind_ok]
  apply WP.spec_bind (copy_into_spec block address.HASH_INDEX_OFFSET _ (by simp [Array.to_slice, hash_offset]))
  intro indexed indexed_is
  have indexed_values : byteValues indexed.val
      = (tweak.take 18 ++ bigEndian 4 hashIndex.val) ++ (before ++ padding) := by
    have word_length : (Array.to_slice (core.num.U32.to_be_bytes hashIndex)).length = 4 := by simp [Array.to_slice]
    have rest_length : (tweak.drop 18).length = 4 := by rw [List.length_drop, tweak_length]
    rw [indexed_is, to_slice_values, u32_bytes, hash_offset, word_length, block_cut]
    rw [List.take_left' start_length, ← List.append_assoc (tweak.take 18),
      List.drop_left' (by rw [List.length_append, start_length, rest_length])]
  apply WP.spec_mono (copy_into_spec indexed tweakable.F_VALUE_OFFSET _ (by simp [Array.to_slice, value_offset]))
  intro result result_is
  have front_length : (tweak.take 18 ++ bigEndian 4 hashIndex.val).length = 22 := by
    rw [List.length_append, start_length, bigEndian_length]
  have slice_length : (Array.to_slice value).length = 16 := by simp [Array.to_slice]
  rw [result_is, to_slice_values, value_offset, slice_length, indexed_values, List.take_left' front_length,
    ← List.append_assoc (tweak.take 18 ++ bigEndian 4 hashIndex.val),
    List.drop_left' (by rw [List.length_append, front_length, before_length]),
    tail_padded _ (by rw [List.length_append, front_length, value_length]; rfl)]

/-- **`chain_value` reads the value of a block of `F`.** -/
theorem chain_value_spec (block : Array Std.U8 64#usize) (tweak value : List Nat)
    (block_is : byteValues block.val = paddedTail (tweak ++ value)) (tweak_length : tweak.length = 22)
    (value_length : value.length = 16) :
    tweakable.chain_value block ⦃ result => byteValues result.val = value ⦄ := by
  have hash_bytes := hash_size
  have value_offset : tweakable.F_VALUE_OFFSET.val = 22 := by simp [tweakable.F_VALUE_OFFSET, address_size]
  unfold tweakable.chain_value
  obtain ⟨stop, stop_is, stop_value⟩ := value_of_spec (Usize.add_spec (x := tweakable.F_VALUE_OFFSET)
    (y := params.HASH_SIZE_BYTES) (by scalar_tac))
  have stop_at : stop.val = 38 := by omega
  obtain ⟨range, range_is, range_length, range_values⟩ := value_of_spec (read_range (Array.to_slice block)
    tweakable.F_VALUE_OFFSET stop (by omega) (by simp [Array.to_slice, stop_at]))
  have copied := copy_same_length (Array.to_slice (Array.repeat 16#usize 0#u8)) range
    (by rw [range_length]; simp [Array.to_slice]; omega)
  have range_is_of_the_array : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) block { start := tweakable.F_VALUE_OFFSET, «end» := stop }
      = ok range := range_is
  simp only [lift, Array.to_slice_mut, bind_ok, uncurry_apply_pair, stop_is, range_is_of_the_array, copied, WP.spec_ok]
  rw [Array.from_slice_val _ _ (by have : range.val.length = range.length := rfl; simp; omega), range_values,
    to_slice_values, block_is, paddedTail, value_offset, stop_at]
  simp only [List.append_assoc]
  rw [List.drop_left' tweak_length, List.take_left' (by omega)]

end ShrincsProofs.Rust.TweakableHashes
