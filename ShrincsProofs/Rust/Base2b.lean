/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

`base_2b` of the Rust crate, as Aeneas translated it (`Rust/Extracted/Base2b.lean`), computes
the specification `Spec.base2b`, for every input: it never panics, never overflows, never reads
out of bounds, and returns exactly the specified values.
-/
import ShrincsProofs.Spec.Base2bLemmas
import ShrincsProofs.Rust.Extracted.Crate

open Aeneas Aeneas.Std Result
open ShrincsProofs.Spec

namespace ShrincsProofs.Rust.Base2b

open bitcoin2050_shrincs

/-- The bytes of a slice, as the specification reads them. -/
def bytesOf (bytes : Slice Std.U8) : List Nat := bytes.val.map (·.val)

theorem bytesOf_bound (bytes : Slice Std.U8) : ∀ byte ∈ bytesOf bytes, byte < 256 := by
  intro byte member
  simp only [bytesOf, List.mem_map] at member
  obtain ⟨element, _, rfl⟩ := member
  have := element.hBounds
  scalar_tac

/-- What the inner loop keeps true: the accumulator holds the `accumulated` bits that start at
bit `start`, and those bits end where the next byte begins. -/
def InnerInvariant (bytes : Slice Std.U8) (bits : Std.U32) (start : Nat) (firstIndex : Std.Usize)
    (firstAccumulated : Std.U32) (state : Std.Usize × Std.U32 × Std.U32) : Prop :=
  let (nextIndex, accumulator, accumulated) := state
  firstIndex.val ≤ nextIndex.val ∧
  accumulated.val = firstAccumulated.val + 8 * (nextIndex.val - firstIndex.val) ∧
  accumulated.val ≤ bits.val + 7 ∧
  start + accumulated.val = 8 * nextIndex.val ∧
  accumulator.val = bitsValue (bytesOf bytes) start accumulated.val

/-- Reading the next byte, or zero past the end. -/
theorem read_byte_spec (bytes : Slice Std.U8) (index : Std.Usize) :
    (if index < bytes.len then bytes.index_usize index else ok 0#u8) ⦃ byte =>
      byte.val = byteAt (bytesOf bytes) index.val ⦄ := by
  split
  · rename_i inside
    have inside_bound : index.val < bytes.length := by scalar_tac
    apply WP.spec_mono (Slice.index_usize_spec bytes index inside_bound)
    intro byte byte_is
    simp [byte_is, byteAt_eq_getD, bytesOf, inside_bound]
  · rename_i outside
    have outside_bound : bytes.length ≤ index.val := by scalar_tac
    simp [WP.spec_ok, byteAt_eq_getD, bytesOf, outside_bound]

theorem inner_loop_spec (bytes : Slice Std.U8) (bits : Std.U32) (start : Nat)
    (nextIndex : Std.Usize) (accumulator accumulated : Std.U32)
    (bitsHigh : bits.val ≤ 16) (firstAccumulated : accumulated.val ≤ 7)
    (room : nextIndex.val + 2 ≤ Usize.max)
    (position : start + accumulated.val = 8 * nextIndex.val)
    (held : accumulator.val = bitsValue (bytesOf bytes) start accumulated.val) :
    indexes.base_2b_loop0_loop0 bytes bits nextIndex accumulator accumulated ⦃ result =>
      start + result.2.2.val = 8 * result.1.val ∧
      result.2.1.val = bitsValue (bytesOf bytes) start result.2.2.val ∧
      bits.val ≤ result.2.2.val ∧ result.2.2.val ≤ bits.val + 7 ∧
      result.1.val ≤ nextIndex.val + 2 ⦄ := by
  unfold indexes.base_2b_loop0_loop0
  apply loop.spec_decr_nat (fun state => bits.val + 8 - state.2.2.val)
    (InnerInvariant bytes bits start nextIndex accumulated)
  · rintro ⟨index, value, count⟩ ⟨index_from, count_eq, count_high, ends_at_byte, holds⟩
    unfold indexes.base_2b_loop0_loop0.body
    simp only at *
    split
    · rename_i count_low
      have count_below : count.val < bits.val := count_low
      have index_room : index.val + 1 ≤ Usize.max := by omega
      apply WP.spec_bind (read_byte_spec bytes index)
      intro byte byte_value
      step as ⟨ index_next, index_next_value ⟩
      have shift_small : indexes.BITS_PER_BYTE.val < 32 := by
        simp [indexes.BITS_PER_BYTE]
      step as ⟨ shifted, shifted_value ⟩
      simp only [lift]
      step as ⟨ count_next, count_next_value ⟩
      unfold InnerInvariant
      have eight : indexes.BITS_PER_BYTE.val = 8 := by simp [indexes.BITS_PER_BYTE]
      have value_bound : value.val < 2 ^ count.val := by
        rw [holds]; exact bitsValue_lt _ _ _
      have value_small : value.val * 2 ^ 8 < 2 ^ 32 := by
        have : 2 ^ count.val ≤ 2 ^ 15 := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have byte_bound : byte.val < 2 ^ 8 := by have := byte.hBounds; scalar_tac
      refine ⟨⟨by omega, by omega, by omega, by omega, ?_⟩, by omega⟩
      have byte_at_bound : byteAt (bytesOf bytes) index.val < 2 ^ 8 := byte_value ▸ byte_bound
      have word_bits : UScalarTy.U32.numBits = 32 := rfl
      simp only [UScalar.val_or, core.convert.num.FromU32U8.from_val_eq, shifted_value, eight,
        Nat.shiftLeft_eq, count_next_value, byte_value, U32.size, U32.numBits, word_bits]
      rw [Nat.mod_eq_of_lt value_small, ← Nat.shiftLeft_eq,
        ← Nat.shiftLeft_add_eq_or_of_lt byte_at_bound, Nat.shiftLeft_eq, bitsValue_add,
        ← bitsValue_byte (bytesOf bytes) (bytesOf_bound bytes) index.val, ← ends_at_byte, holds]
    · rename_i count_high_enough
      simp only [WP.spec_ok]
      have : bits.val ≤ count.val := by scalar_tac
      refine ⟨ends_at_byte, holds, this, count_high, by omega⟩
  · exact ⟨le_refl _, by simp, by omega, position, held⟩

/-- What the outer loop keeps true: `count` values are written, the rest are still zero, and the
accumulator holds the `accumulated` bits that follow them. -/
def OuterInvariant (bytes : Slice Std.U8) (bits : Std.U32) (OUT : Std.Usize)
    (state : Array Std.U16 OUT × Std.Usize × Std.U32 × Std.U32 × Std.Usize) : Prop :=
  let (values, nextIndex, accumulator, accumulated, count) := state
  count.val ≤ OUT.val ∧ accumulated.val ≤ 7 ∧ nextIndex.val ≤ 2 * count.val ∧
  count.val * bits.val + accumulated.val = 8 * nextIndex.val ∧
  accumulator.val = bitsValue (bytesOf bytes) (count.val * bits.val) accumulated.val ∧
  values.val.map (·.val)
    = base2b (bytesOf bytes) bits.val count.val ++ List.replicate (OUT.val - count.val) 0

/-- Writing value `count` turns the zero at `count` into it. -/
theorem written_values (bytes : List Nat) (bits count total value : Nat) (inside : count < total) :
    (base2b bytes bits count ++ List.replicate (total - count) 0).set count value
      = base2b bytes bits count ++ value :: List.replicate (total - (count + 1)) 0 := by
  have rest : total - count = (total - (count + 1)) + 1 := by omega
  rw [rest, List.replicate_succ, List.set_append_right count value (by simp [base2b_length])]
  simp [base2b_length]

theorem outer_loop_spec (bytes : Slice Std.U8) (bits mask : Std.U32) (OUT : Std.Usize)
    (bitsHigh : bits.val ≤ 16) (maskValue : mask.val = 2 ^ bits.val - 1)
    (room : 2 * OUT.val ≤ Usize.max)
    (values : Array Std.U16 OUT) (nextIndex : Std.Usize) (accumulator accumulated : Std.U32)
    (count : Std.Usize)
    (start : OuterInvariant bytes bits OUT (values, nextIndex, accumulator, accumulated, count)) :
    indexes.base_2b_loop0 bytes bits values nextIndex accumulator accumulated mask count
      ⦃ result => result.val.map (·.val) = base2b (bytesOf bytes) bits.val OUT.val ⦄ := by
  unfold indexes.base_2b_loop0
  apply loop.spec_decr_nat (fun state => OUT.val - state.2.2.2.2.val) (OuterInvariant bytes bits OUT)
  · rintro ⟨values, index, value, held_bits, count⟩
      ⟨count_high, held_low, index_high, ends_at_byte, holds, written⟩
    unfold indexes.base_2b_loop0.body
    simp only at *
    split
    · rename_i count_low
      have count_below : count.val < OUT.val := count_low
      have scaled_bits : count.val * bits.val ≤ count.val * 16 := Nat.mul_le_mul_left _ bitsHigh
      apply WP.spec_bind (inner_loop_spec bytes bits (count.val * bits.val) index value held_bits
        bitsHigh held_low (by omega) ends_at_byte holds)
      rintro ⟨index_after, value_after, bits_after⟩ ⟨ends_after, holds_after, enough, few, index_after_high⟩
      simp only at ends_after holds_after enough few index_after_high
      step as ⟨ leftover, leftover_value ⟩
      step as ⟨ shifted, shifted_value ⟩
      simp only [lift]
      step as ⟨ unit, unit_value ⟩
      have word_bits : UScalarTy.U32.numBits = 32 := rfl
      have leftover_small : leftover.val ≤ 7 := by omega
      have one_value : (1#u32).val = 1 := by simp
      have unit_is : unit.val = 2 ^ leftover.val := by
        have power_small : 2 ^ leftover.val ≤ 2 ^ 7 := Nat.pow_le_pow_right (by norm_num) leftover_small
        simp only [unit_value, U32.size, U32.numBits, word_bits, Nat.shiftLeft_eq, Nat.one_mul]
        exact Nat.mod_eq_of_lt (by omega)
      have unit_positive : (1#u32).val ≤ unit.val := by
        rw [unit_is, one_value]; exact Nat.one_le_two_pow
      step as ⟨ low_mask, low_mask_value ⟩
      simp only [indexes.low_16_bits]
      have count_inside : count.val < values.length := by simp; omega
      step as ⟨ values_after, values_after_value ⟩
      step as ⟨ count_after, count_after_value ⟩
      unfold OuterInvariant
      simp only
      have split_bits : bits_after.val = bits.val + leftover.val := by omega
      have high_bound := bitsValue_lt (bytesOf bytes) (count.val * bits.val) bits.val
      have low_bound := bitsValue_lt (bytesOf bytes) (count.val * bits.val + bits.val) leftover.val
      have value_split : value_after.val
          = bitsValue (bytesOf bytes) (count.val * bits.val) bits.val * 2 ^ leftover.val
            + bitsValue (bytesOf bytes) (count.val * bits.val + bits.val) leftover.val := by
        rw [holds_after, split_bits, bitsValue_add]
      have next_start : count_after.val * bits.val = count.val * bits.val + bits.val := by
        rw [count_after_value, Nat.succ_mul]
      have high_is : shifted.val = bitsValue (bytesOf bytes) (count.val * bits.val) bits.val := by
        rw [shifted_value, Nat.shiftRight_eq_div_pow, value_split, Nat.mul_comm,
          Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt low_bound, Nat.add_zero]
      have value_is : (UScalar.cast UScalarTy.U16 (shifted &&& mask)).val
          = bitsValue (bytesOf bytes) (count.val * bits.val) bits.val := by
        have narrow : 2 ^ bits.val ≤ 2 ^ UScalarTy.U16.numBits :=
          Nat.pow_le_pow_right (by norm_num) (by simp [UScalarTy.numBits]; omega)
        rw [UScalar.cast_val_eq, UScalar.val_and, maskValue, Nat.and_two_pow_sub_one_eq_mod,
          high_is, Nat.mod_eq_of_lt high_bound, Nat.mod_eq_of_lt (by omega)]
      refine ⟨⟨by omega, by omega, by omega, by rw [next_start]; omega, ?_, ?_⟩, by omega⟩
      · rw [UScalar.val_and, low_mask_value, unit_is, Nat.and_two_pow_sub_one_eq_mod, value_split,
          next_start, Nat.mul_add_mod_of_lt low_bound]
      · rw [values_after_value, Array.set_val_eq, List.map_set, written, value_is,
          written_values _ _ _ _ _ count_below, count_after_value, base2b_succ, List.append_assoc]
        rfl
    · rename_i count_done
      simp only [WP.spec_ok]
      have : count.val = OUT.val := by scalar_tac
      rw [written, this, Nat.sub_self, List.replicate_zero, List.append_nil]
  · exact start

/-- **`base_2b` of the crate computes the specification.** For every byte slice, every value
width from 1 to 16 and every output length `OUT` whose array fits in memory, the function returns
(it does not panic, overflow or read out of bounds), and its values are those of `Spec.base2b`. -/
theorem base_2b_spec (OUT : Std.Usize) (bytes : Slice Std.U8) (bits : Std.U32)
    (bitsLow : 1 ≤ bits.val) (bitsHigh : bits.val ≤ 16) (room : 2 * OUT.val ≤ Usize.max) :
    indexes.base_2b OUT bytes bits ⦃ values =>
      values.val.map (·.val) = base2b (bytesOf bytes) bits.val OUT.val ⦄ := by
  unfold indexes.base_2b
  have at_least_one : bits ≥ 1#u32 := by scalar_tac
  have at_most_sixteen : bits ≤ indexes.MAX_BITS_PER_VALUE := by
    simp [indexes.MAX_BITS_PER_VALUE]; scalar_tac
  step
  step
  step as ⟨ unit, unit_value ⟩
  have word_bits : UScalarTy.U32.numBits = 32 := rfl
  have unit_is : unit.val = 2 ^ bits.val := by
    have power_small : 2 ^ bits.val ≤ 2 ^ 16 := Nat.pow_le_pow_right (by norm_num) bitsHigh
    simp only [unit_value, U32.size, U32.numBits, word_bits, Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.mod_eq_of_lt (by omega)
  have unit_positive : (1#u32).val ≤ unit.val := by
    rw [unit_is]; simp
  step as ⟨ mask, mask_value ⟩
  apply outer_loop_spec bytes bits mask OUT bitsHigh (by rw [mask_value, unit_is]) room
  unfold OuterInvariant
  simp [bitsValue, base2b]

end ShrincsProofs.Rust.Base2b
