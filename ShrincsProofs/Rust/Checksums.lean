/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

`wots_tw_message_to_indexes` and `wots_c_constant_sum_indexes` of the Rust crate, as Aeneas
translated them (`Rust/Extracted/Crate.lean`), compute the specification of
`Spec/Indexes.lean` for every input: no panic, no overflow, no read out of bounds.
-/
import ShrincsProofs.Spec.Indexes
import ShrincsProofs.Rust.Base2b

open Aeneas Aeneas.Std Result
open ShrincsProofs.Spec

namespace ShrincsProofs.Rust.Checksums

open bitcoin2050_shrincs
open ShrincsProofs.Rust.Base2b

/-! ## Facts about lists -/

theorem indexSum_append_single (indexes : List Nat) (index : Nat) :
    indexSum (indexes ++ [index]) = indexSum indexes + index := by
  simp [indexSum, List.foldl_append]

theorem indexSum_take_succ (indexes : List Nat) (count : Nat) (inside : count < indexes.length) :
    indexSum (indexes.take (count + 1)) = indexSum (indexes.take count) + indexes[count] := by
  rw [List.take_add_one, List.getElem?_eq_getElem inside, Option.toList_some, indexSum_append_single]

/-- The sum of `count` indexes below `2 ^ 4` is at most `15 * count`. -/
theorem indexSum_take_le (indexes : List Nat) (small : ∀ index ∈ indexes, index < 2 ^ 4) :
    ∀ count, indexSum (indexes.take count) ≤ 15 * count := by
  intro count
  induction count with
  | zero => simp [indexSum]
  | succ count induction_hypothesis =>
    by_cases inside : count < indexes.length
    · rw [indexSum_take_succ _ _ inside]
      have := small _ (List.getElem_mem inside)
      omega
    · rw [List.take_of_length_le (by omega)]
      rw [List.take_of_length_le (by omega)] at induction_hypothesis
      omega

/-- Writing at the end of a filled prefix turns the first of the zeros into the value. -/
theorem written_after (front : List Nat) (total value : Nat) (inside : front.length < total) :
    (front ++ List.replicate (total - front.length) 0).set front.length value
      = (front ++ [value]) ++ List.replicate (total - (front.length + 1)) 0 := by
  have rest : total - front.length = (total - (front.length + 1)) + 1 := by omega
  rw [rest, List.replicate_succ, List.set_append_right _ _ (le_refl _)]
  simp

/-- One more value copied: the prefix grows by it, the zeros shrink by one. -/
theorem copy_step (values : List Nat) (position total : Nat) (inside : position < values.length)
    (fits : position < total) :
    (values.take position ++ List.replicate (total - position) 0).set position values[position]
      = values.take (position + 1) ++ List.replicate (total - (position + 1)) 0 := by
  have prefix_length : (values.take position).length = position := by simp; omega
  have step := written_after (values.take position) total values[position] (by omega)
  rw [prefix_length] at step
  rw [step, List.take_add_one, List.getElem?_eq_getElem inside]
  rfl

/-! ## The copying loops: each index is written as a byte, and summed -/

/-- What the copying loop of `wots_c_constant_sum_indexes` keeps true. -/
def CopyInvariant {total : Std.Usize} (values : List Nat)
    (state : Array Std.U8 total × Std.U32 × Std.Usize) : Prop :=
  let (written, sum, position) := state
  position.val ≤ 32 ∧ sum.val = indexSum (values.take position.val) ∧
  written.val.map (·.val) = values.take position.val ++ List.replicate (total.val - position.val) 0

/-- One index below `2 ^ 4`, as a byte. -/
theorem low_byte_spec (value : Std.U32) (small : value.val < 2 ^ 4) :
    indexes.low_byte value ⦃ byte => byte.val = value.val ⦄ := by
  unfold indexes.low_byte
  simp only [WP.spec_ok, UScalar.cast_val_eq]
  have byte_bits : UScalarTy.U8.numBits = 8 := rfl
  rw [byte_bits]
  omega

theorem constant_sum_loop_spec (source : Array Std.U16 32#usize) (written : Array Std.U8 32#usize)
    (sum : Std.U32) (position : Std.Usize)
    (small : ∀ value ∈ source.val.map (·.val), value < 2 ^ 4)
    (start : CopyInvariant (source.val.map (·.val)) (written, sum, position)) :
    indexes.wots_c_constant_sum_indexes_loop source written sum position ⦃ result =>
      result.1.val.map (·.val) = source.val.map (·.val) ∧
      result.2.val = indexSum (source.val.map (·.val)) ⦄ := by
  unfold indexes.wots_c_constant_sum_indexes_loop
  apply loop.spec_decr_nat (fun state => 32 - state.2.2.val)
    (CopyInvariant (source.val.map (·.val)))
  · rintro ⟨written, sum, position⟩ ⟨position_high, sum_is, written_is⟩
    unfold indexes.wots_c_constant_sum_indexes_loop.body
    simp only at *
    have chain_count : params.WOTS_C_CHAIN_COUNT.val = 32 := by simp [params.WOTS_C_CHAIN_COUNT]
    split
    · rename_i position_low
      have position_below : position.val < 32 := by scalar_tac
      have inside : position.val < source.length := by simp; omega
      step as ⟨ element, element_is ⟩
      simp only [lift]
      have element_value : element.val = (source.val.map (·.val))[position.val]'(by simp; omega) := by
        simp [element_is]
      have element_small : element.val < 2 ^ 4 := by
        rw [element_value]; exact small _ (List.getElem_mem _)
      have sum_bound : sum.val ≤ 15 * position.val := by
        rw [sum_is]; exact indexSum_take_le _ small _
      have widened : (core.convert.num.FromU32U16.from element).val = element.val :=
        core.convert.num.FromU32U16.from_val_eq element
      have sum_room : sum.val + (core.convert.num.FromU32U16.from element).val ≤ U32.max := by
        rw [widened]; scalar_tac
      step as ⟨ sum_next, sum_next_value ⟩
      apply WP.spec_bind (low_byte_spec _ (by rw [widened]; exact element_small))
      intro byte byte_value
      have position_inside : position.val < written.length := by simp; omega
      step as ⟨ written_next, written_next_value ⟩
      step as ⟨ position_next, position_next_value ⟩
      unfold CopyInvariant
      refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
      · rw [sum_next_value, position_next_value, widened, sum_is, element_value,
          indexSum_take_succ _ _ (by simp; omega)]
      · rw [written_next_value, Array.set_val_eq, List.map_set, written_is, byte_value, widened,
          element_value, copy_step _ _ _ (by simp; omega) (by simp; omega), position_next_value]
    · rename_i position_done
      simp only [WP.spec_ok]
      have position_end : position.val = 32 := by scalar_tac
      have whole : (source.val.map (·.val)).take 32 = source.val.map (·.val) :=
        List.take_of_length_le (by simp)
      rw [position_end, whole] at sum_is
      have no_zeros : (32#usize : Std.Usize).val - 32 = 0 := by simp
      rw [position_end, whole, no_zeros, List.replicate_zero, List.append_nil] at written_is
      exact ⟨written_is, sum_is⟩
  · exact start

theorem message_copy_loop_spec (source : Array Std.U16 32#usize) (written : Array Std.U8 35#usize)
    (sum : Std.U32) (position : Std.Usize)
    (small : ∀ value ∈ source.val.map (·.val), value < 2 ^ 4)
    (start : CopyInvariant (source.val.map (·.val)) (written, sum, position)) :
    indexes.wots_tw_message_to_indexes_loop0 source written sum position ⦃ result =>
      result.1.val.map (·.val) = source.val.map (·.val) ++ List.replicate 3 0 ∧
      result.2.val = indexSum (source.val.map (·.val)) ⦄ := by
  unfold indexes.wots_tw_message_to_indexes_loop0
  apply loop.spec_decr_nat (fun state => 32 - state.2.2.val)
    (CopyInvariant (source.val.map (·.val)))
  · rintro ⟨written, sum, position⟩ ⟨position_high, sum_is, written_is⟩
    unfold indexes.wots_tw_message_to_indexes_loop0.body
    simp only at *
    have chain_count : params.WOTS_TW_CHAIN_COUNT1.val = 32 := by simp [params.WOTS_TW_CHAIN_COUNT1]
    split
    · rename_i position_low
      have position_below : position.val < 32 := by scalar_tac
      have inside : position.val < source.length := by simp; omega
      step as ⟨ element, element_is ⟩
      simp only [lift]
      have element_value : element.val = (source.val.map (·.val))[position.val]'(by simp; omega) := by
        simp [element_is]
      have element_small : element.val < 2 ^ 4 := by
        rw [element_value]; exact small _ (List.getElem_mem _)
      have sum_bound : sum.val ≤ 15 * position.val := by
        rw [sum_is]; exact indexSum_take_le _ small _
      have widened : (core.convert.num.FromU32U16.from element).val = element.val :=
        core.convert.num.FromU32U16.from_val_eq element
      have sum_room : sum.val + (core.convert.num.FromU32U16.from element).val ≤ U32.max := by
        rw [widened]; scalar_tac
      step as ⟨ sum_next, sum_next_value ⟩
      apply WP.spec_bind (low_byte_spec _ (by rw [widened]; exact element_small))
      intro byte byte_value
      have position_inside : position.val < written.length := by simp; omega
      step as ⟨ written_next, written_next_value ⟩
      step as ⟨ position_next, position_next_value ⟩
      unfold CopyInvariant
      refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
      · rw [sum_next_value, position_next_value, widened, sum_is, element_value,
          indexSum_take_succ _ _ (by simp; omega)]
      · rw [written_next_value, Array.set_val_eq, List.map_set, written_is, byte_value, widened,
          element_value, copy_step _ _ _ (by simp; omega) (by simp; omega), position_next_value]
    · rename_i position_done
      simp only [WP.spec_ok]
      have position_end : position.val = 32 := by scalar_tac
      have whole : (source.val.map (·.val)).take 32 = source.val.map (·.val) :=
        List.take_of_length_le (by simp)
      rw [position_end, whole] at sum_is
      have three_zeros : (35#usize : Std.Usize).val - 32 = 3 := by simp
      rw [position_end, whole, three_zeros] at written_is
      exact ⟨written_is, sum_is⟩
  · exact start

/-- The bytes of a 16-byte array, as the specification reads them. -/
theorem bytesOf_to_slice (bytes : Array Std.U8 16#usize) :
    bytesOf (Array.to_slice bytes) = bytes.val.map (·.val) := by
  simp [bytesOf, Array.to_slice]

/-- **`wots_c_constant_sum_indexes` computes the specification**: the indexes of the grinding hash
when they sum to 240, none otherwise, for every 16-byte hash. -/
theorem wots_c_constant_sum_indexes_spec (grindHash : Array Std.U8 16#usize) :
    indexes.wots_c_constant_sum_indexes grindHash ⦃ result =>
      result.map (fun chainIndexes => chainIndexes.val.map (·.val))
        = wotsCConstantSumIndexes (grindHash.val.map (·.val)) ⦄ := by
  unfold indexes.wots_c_constant_sum_indexes
  simp only [lift]
  have chain_bits : params.WOTS_C_CHAIN_BITS.val = 4 := by simp [params.WOTS_C_CHAIN_BITS]
  have room : 2 * (32#usize : Std.Usize).val ≤ Usize.max := by scalar_tac
  step with base_2b_spec as ⟨ values, values_is ⟩
  rw [bytesOf_to_slice, chain_bits] at values_is
  have small : ∀ value ∈ values.val.map (·.val), value < 2 ^ 4 := by
    rw [values_is]; exact base2b_lt _ _ _
  have start : CopyInvariant (values.val.map (·.val)) (Array.repeat 32#usize 0#u8, 0#u32, 0#usize) := by
    simp [CopyInvariant, indexSum]
  step with constant_sum_loop_spec as ⟨ written, sum, written_is, sum_is ⟩
  have constant_sum : params.WOTS_C_CONSTANT_SUM.val = 240 := by simp [params.WOTS_C_CONSTANT_SUM]
  unfold wotsCConstantSumIndexes
  simp only [chainBits, wotsCChains, wotsCConstantSum, ← values_is]
  split
  · rename_i equal_sums
    have sums : indexSum (values.val.map (·.val)) = 240 := by
      rw [← sum_is, ← constant_sum]; exact congrArg (·.val) equal_sums
    simp [WP.spec_ok, sums, written_is]
  · rename_i different_sums
    have sums : indexSum (values.val.map (·.val)) ≠ 240 := by
      rw [← sum_is, ← constant_sum]; intro same; exact different_sums (UScalar.eq_of_val_eq same)
    simp [WP.spec_ok, sums]

/-! ## The checksum loop: index `2 - i` holds bits `4i` to `4i + 3` of the checksum -/

/-- Bits `4 * shiftIndex` to `4 * shiftIndex + 3` of the checksum. -/
def checksumIndex (checksum shiftIndex : Nat) : Nat :=
  checksum / 2 ^ (chainBits * shiftIndex) % 2 ^ chainBits

/-- The three checksum slots once `written` of them are filled, from the last one. -/
def checksumSlots (checksum written : Nat) : List Nat :=
  (List.range 3).map fun slot => if 2 - slot < written then checksumIndex checksum (2 - slot) else 0

theorem checksumSlots_none (checksum : Nat) : checksumSlots checksum 0 = List.replicate 3 0 := by
  simp [checksumSlots, List.range_succ]

theorem checksumSlots_all (checksum : Nat) :
    checksumSlots checksum 3
      = (List.range wotsTwChecksumChains).reverse.map (checksumIndex checksum) := by
  simp [checksumSlots, wotsTwChecksumChains, List.range_succ]

/-- Filling slot `2 - written` with its index. -/
theorem checksumSlots_step (checksum written : Nat) (remaining : written < 3) :
    (checksumSlots checksum written).set (2 - written) (checksumIndex checksum written)
      = checksumSlots checksum (written + 1) := by
  rcases (by omega : written = 0 ∨ written = 1 ∨ written = 2) with rfl | rfl | rfl <;>
    simp [checksumSlots, List.range_succ]

/-- What the checksum loop keeps true. -/
def ChecksumInvariant (front : List Nat) (checksum : Nat)
    (state : Array Std.U8 35#usize × Std.U32) : Prop :=
  let (written, filled) := state
  filled.val ≤ 3 ∧ written.val.map (·.val) = front ++ checksumSlots checksum filled.val

theorem checksum_loop_spec (front : List Nat) (front_length : front.length = 32)
    (written : Array Std.U8 35#usize) (checksum mask filled : Std.U32)
    (mask_value : mask.val = 2 ^ 4 - 1)
    (start : ChecksumInvariant front checksum.val (written, filled)) :
    indexes.wots_tw_message_to_indexes_loop1 written checksum mask filled ⦃ result =>
      result.val.map (·.val) = front ++ checksumSlots checksum.val 3 ⦄ := by
  unfold indexes.wots_tw_message_to_indexes_loop1
  apply loop.spec_decr_nat (fun state => 3 - state.2.val) (ChecksumInvariant front checksum.val)
  · rintro ⟨written, filled⟩ ⟨filled_high, written_is⟩
    unfold indexes.wots_tw_message_to_indexes_loop1.body
    simp only at *
    have index_count : indexes.CHECKSUM_INDEX_COUNT.val = 3 := by simp [indexes.CHECKSUM_INDEX_COUNT]
    have chain_bits : params.WOTS_TW_CHAIN_BITS.val = 4 := by simp [params.WOTS_TW_CHAIN_BITS]
    have chain_count : params.WOTS_TW_CHAIN_COUNT.val = 35 := by simp [params.WOTS_TW_CHAIN_COUNT]
    split
    · rename_i filled_low
      have filled_below : filled.val < 3 := by scalar_tac
      step as ⟨ shift, shift_value ⟩
      step as ⟨ last_slot, last_slot_value ⟩
      apply WP.spec_bind (low_byte_spec filled (by omega))
      intro filled_byte filled_byte_value
      simp only [lift]
      have widened : (core.convert.num.FromUsizeU8.from filled_byte).val = filled.val := by
        rw [core.convert.num.FromUsizeU8.from_val_eq, filled_byte_value]
      step as ⟨ slot, slot_value ⟩
      step as ⟨ shifted, shifted_value ⟩
      have index_small : (shifted &&& mask).val < 2 ^ 4 := by
        rw [UScalar.val_and, mask_value, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by norm_num)
      apply WP.spec_bind (low_byte_spec _ index_small)
      intro index_byte index_byte_value
      have slot_inside : slot.val < written.length := by simp; omega
      step as ⟨ written_next, written_next_value ⟩
      step as ⟨ filled_next, filled_next_value ⟩
      unfold ChecksumInvariant
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      have slot_is : slot.val = front.length + (2 - filled.val) := by omega
      have index_is : index_byte.val = checksumIndex checksum.val filled.val := by
        rw [index_byte_value, UScalar.val_and, mask_value, Nat.and_two_pow_sub_one_eq_mod,
          shifted_value, Nat.shiftRight_eq_div_pow, shift_value, chain_bits]
        rfl
      rw [written_next_value, Array.set_val_eq, List.map_set, written_is, slot_is, index_is,
        List.set_append_right _ _ (by omega), Nat.add_sub_cancel_left, checksumSlots_step _ _ filled_below,
        filled_next_value]
    · rename_i filled_done
      have filled_end : filled.val = 3 := by scalar_tac
      rw [filled_end] at written_is
      simp only [WP.spec_ok]
      exact written_is
  · exact start

/-- **`wots_tw_message_to_indexes` computes the specification**: the 32 indexes of the message,
then its checksum on 3 indexes, for every 16-byte message. -/
theorem wots_tw_message_to_indexes_spec (message : Array Std.U8 16#usize) :
    indexes.wots_tw_message_to_indexes message ⦃ chainIndexes =>
      chainIndexes.val.map (·.val) = wotsTwMessageToIndexes (message.val.map (·.val)) ⦄ := by
  unfold indexes.wots_tw_message_to_indexes
  simp only [lift]
  have chain_bits : params.WOTS_TW_CHAIN_BITS.val = 4 := by simp [params.WOTS_TW_CHAIN_BITS]
  have room : 2 * (32#usize : Std.Usize).val ≤ Usize.max := by scalar_tac
  step with base_2b_spec as ⟨ values, values_is ⟩
  rw [bytesOf_to_slice, chain_bits] at values_is
  have small : ∀ value ∈ values.val.map (·.val), value < 2 ^ 4 := by
    rw [values_is]; exact base2b_lt _ _ _
  have start : CopyInvariant (values.val.map (·.val)) (Array.repeat 35#usize 0#u8, 0#u32, 0#usize) := by
    simp [CopyInvariant, indexSum]
  step with message_copy_loop_spec as ⟨ written, sum, written_is, sum_is ⟩
  have checksum_max : params.WOTS_TW_CHECKSUM_MAX.val = 480 := by simp [params.WOTS_TW_CHECKSUM_MAX]
  have sum_bound : sum.val ≤ 480 := by
    have whole := indexSum_take_le _ small 32
    rw [List.take_of_length_le (by simp)] at whole
    omega
  step as ⟨ checksum, checksum_value ⟩
  step as ⟨ unit, unit_value ⟩
  have unit_is : unit.val = 2 ^ 4 := by
    rw [unit_value, chain_bits]; simp [U32.size, U32.numBits, Nat.shiftLeft_eq]
  have unit_positive : (1#u32).val ≤ unit.val := by rw [unit_is]; simp
  step as ⟨ mask, mask_value ⟩
  have front_length : (values.val.map (·.val)).length = 32 := by simp
  have loop_start : ChecksumInvariant (values.val.map (·.val)) checksum.val (written, 0#u32) := by
    unfold ChecksumInvariant
    exact ⟨by simp, written_is⟩
  step with checksum_loop_spec as ⟨ result, result_is ⟩
  rw [result_is, checksumSlots_all, checksum_value, checksum_max, sum_is, values_is]
  rfl

/-! ## The indexes of a message -/

/-- An index of the message map never passes the end of its chain, the checksum included. -/
theorem message_index_le (message : List Nat) (chain : Nat) : (wotsTwMessageToIndexes message).getD chain 0 ≤ 15 := by
  have all_small : ∀ index ∈ wotsTwMessageToIndexes message, index < 2 ^ 4 := by
    intro index member
    rw [wotsTwMessageToIndexes, List.mem_append, List.mem_map] at member
    rcases member with of_the_message | ⟨shiftIndex, _, of_the_checksum⟩
    · exact base2b_lt _ _ _ index of_the_message
    · rw [← of_the_checksum]
      exact Nat.mod_lt _ (by norm_num)
  rw [List.getD_eq_getElem?_getD]
  cases read : (wotsTwMessageToIndexes message)[chain]? with
  | none => simp
  | some index =>
    have := all_small index (List.mem_of_getElem? read)
    simp only [Option.getD_some]
    omega

/-- The indexes that a counter gives are below 16, and their sum is 240. -/
theorem constant_sum_indexes {grindHash indexes : List Nat} (found : some indexes = wotsCConstantSumIndexes grindHash) :
    (∀ index ∈ indexes, index ≤ 15) ∧ indexSum indexes = 240 := by
  rw [wotsCConstantSumIndexes] at found
  dsimp only at found
  split at found
  · rename_i sum_is
    rw [Option.some.injEq] at found
    subst found
    refine ⟨fun index member => ?_, sum_is⟩
    have := base2b_lt _ _ _ index member
    simp only [chainBits] at this
    omega
  · cases found

end ShrincsProofs.Rust.Checksums
