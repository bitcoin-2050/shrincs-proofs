/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

Facts about the specification of `base_2b`, used by the proofs of both implementations: a run
of bits splits into two runs, a run of `w` bits is below `2 ^ w`, and eight bits that start on a
byte boundary are that byte.
-/
import ShrincsProofs.Spec.Base2b
import Mathlib.Tactic.Ring

namespace ShrincsProofs.Spec

/-- The byte at `index` is the library's lookup, zero past the end. -/
theorem byteAt_eq_getD (bytes : List Nat) (index : Nat) : byteAt bytes index = bytes[index]?.getD 0 := by
  induction bytes generalizing index with
  | nil => simp [byteAt]
  | cons byte rest induction_hypothesis =>
    cases index with
    | zero => simp [byteAt]
    | succ index => simp [byteAt, induction_hypothesis]

/-- The fold behind `bitsValue`, from any starting value. -/
def bitsFold (bytes : List Nat) (start : Nat) (initial : Nat) (width : Nat) : Nat :=
  (List.range width).foldl (fun value offset => 2 * value + bitAt bytes (start + offset)) initial

theorem bitsValue_eq_bitsFold (bytes : List Nat) (start width : Nat) :
    bitsValue bytes start width = bitsFold bytes start 0 width := rfl

theorem bitAt_le_one (bytes : List Nat) (position : Nat) : bitAt bytes position ≤ 1 := by
  unfold bitAt
  omega

theorem bitsFold_succ (bytes : List Nat) (start initial width : Nat) :
    bitsFold bytes start initial (width + 1)
      = 2 * bitsFold bytes start initial width + bitAt bytes (start + width) := by
  simp [bitsFold, List.range_succ, List.foldl_append]

/-- A starting value is shifted left by the width. -/
theorem bitsFold_initial (bytes : List Nat) (start initial width : Nat) :
    bitsFold bytes start initial width
      = initial * 2 ^ width + bitsFold bytes start 0 width := by
  induction width with
  | zero => simp [bitsFold]
  | succ width induction_hypothesis =>
    rw [bitsFold_succ, bitsFold_succ, induction_hypothesis, Nat.pow_succ]
    ring

theorem bitsValue_lt (bytes : List Nat) (start width : Nat) :
    bitsValue bytes start width < 2 ^ width := by
  rw [bitsValue_eq_bitsFold]
  induction width with
  | zero => simp [bitsFold]
  | succ width induction_hypothesis =>
    rw [bitsFold_succ, Nat.pow_succ]
    have bit_bound := bitAt_le_one bytes (start + width)
    omega

/-- A run of `first + second` bits is the first run, shifted, plus the second. -/
theorem bitsValue_add (bytes : List Nat) (start first second : Nat) :
    bitsValue bytes start (first + second)
      = bitsValue bytes start first * 2 ^ second + bitsValue bytes (start + first) second := by
  induction second with
  | zero => simp [bitsValue]
  | succ second induction_hypothesis =>
    have step_whole := bitsFold_succ bytes start 0 (first + second)
    have step_second := bitsFold_succ bytes (start + first) 0 second
    rw [← bitsValue_eq_bitsFold, ← bitsValue_eq_bitsFold] at step_whole step_second
    rw [← Nat.add_assoc, step_whole, induction_hypothesis, step_second, Nat.pow_succ,
      Nat.add_assoc start first second]
    ring

/-- A byte is its eight bits, most significant first; checked by the kernel on all 256 bytes. -/
theorem byte_from_bits : ∀ byte, byte < 256 →
    2 * (2 * (2 * (2 * (2 * (2 * (2 * (2 * 0 + byte / 128 % 2) + byte / 64 % 2) + byte / 32 % 2)
      + byte / 16 % 2) + byte / 8 % 2) + byte / 4 % 2) + byte / 2 % 2) + byte / 1 % 2 = byte := by
  decide +kernel

/-- Eight bits that start on a byte boundary are the byte, zero past the end. -/
theorem bitsValue_byte (bytes : List Nat) (all_bytes : ∀ byte ∈ bytes, byte < 256)
    (index : Nat) : bitsValue bytes (8 * index) 8 = byteAt bytes index := by
  have position_byte : ∀ offset, offset < 8 → (8 * index + offset) / 8 = index := by
    intro offset offset_bound
    omega
  have position_bit : ∀ offset, offset < 8 → (8 * index + offset) % 8 = offset := by
    intro offset offset_bound
    omega
  have first_byte : 8 * index / 8 = index := by omega
  have first_bit : 8 * index % 8 = 0 := by omega
  have byte_bound : byteAt bytes index < 256 := by
    rw [byteAt_eq_getD]
    cases lookup : bytes[index]? with
    | none => simp
    | some byte => simpa using all_bytes byte (List.mem_of_getElem? lookup)
  simp only [bitsValue, bitAt, bitsPerByte, List.range_succ, List.range_zero,
    List.nil_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp only [position_byte 1 (by omega), position_byte 2 (by omega),
    position_byte 3 (by omega), position_byte 4 (by omega), position_byte 5 (by omega),
    position_byte 6 (by omega), position_byte 7 (by omega),
    position_bit 1 (by omega), position_bit 2 (by omega), position_bit 3 (by omega),
    position_bit 4 (by omega), position_bit 5 (by omega), position_bit 6 (by omega),
    position_bit 7 (by omega), Nat.add_zero, first_byte, first_bit, Nat.reduceSub, Nat.reducePow]
  exact byte_from_bits _ byte_bound

/-- The specification grows by one value at a time. -/
theorem base2b_succ (bytes : List Nat) (bits count : Nat) :
    base2b bytes bits (count + 1) = base2b bytes bits count ++ [bitsValue bytes (count * bits) bits] := by
  simp [base2b, List.range_succ]

theorem base2b_length (bytes : List Nat) (bits count : Nat) :
    (base2b bytes bits count).length = count := by
  simp [base2b]

/-- Value `index` of `base2b`. -/
theorem base2b_getElem (bytes : List Nat) (bits count index : Nat) (inside : index < count) :
    (base2b bytes bits count)[index]'(by simp [base2b_length, inside])
      = bitsValue bytes (index * bits) bits := by
  simp [base2b]

/-- Every value of `base2b` has at most `bits` bits. -/
theorem base2b_lt (bytes : List Nat) (bits count : Nat) :
    ∀ value ∈ base2b bytes bits count, value < 2 ^ bits := by
  intro value member
  simp only [base2b, List.mem_map] at member
  obtain ⟨index, _, rfl⟩ := member
  exact bitsValue_lt bytes (index * bits) bits

end ShrincsProofs.Spec
