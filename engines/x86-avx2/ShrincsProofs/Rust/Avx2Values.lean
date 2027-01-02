/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

Eight values of sixteen bytes in four registers: the word `j` of the value `i` is the doubleword `i` of the register
`j`. Loaded from their bytes, and written back to them.
-/
import ShrincsProofs.Rust.Avx2Vectors
import ShrincsProofs.Rust.PortableEngine

open Aeneas Aeneas.Std Result
open ShrincsProofs.Spec.Sha256 ShrincsProofs.Spec.Instructions ShrincsProofs.Rust.Bytes ShrincsProofs.Rust.Chunks
open ShrincsProofs.Rust.Copies ShrincsProofs.Rust.TweakableHashes ShrincsProofs.Rust.Avx2Vectors

namespace ShrincsProofs.Rust.Avx2Values

open bitcoin2050_shrincs

/-- A value, as the crate holds it. -/
abbrev Value := Array Std.U8 16#usize

/-- The bytes of the value that four registers hold at one place. -/
def valueAt (registers : Array Avx2.Register 4#usize) (place : Nat) : List Nat :=
    wordBytes (wordsAt registers.val place)

/-! ## Rows and columns -/

theorem dword_punpcklqdq (first second : Avx2.Register) (place : Nat) (inside : place < 8) :
    Avx2.dword (Avx2.punpcklqdq first second) place
      = Avx2.dword (if place / 2 % 2 = 0 then first else second) (place / 4 * 4 + place % 2) := by
  have half (at_ : Nat → BitVec 64) (k : Nat) (small : k < 4) (low : Nat) (bit : low < 2) :
      Avx2.dword (Avx2.ofQwords at_) (2 * k + low) = (at_ k).extractLsb' (32 * low) 32 := by
    rw [Avx2.dword_of_qword, show (2 * k + low) / 2 = k by omega, show (2 * k + low) % 2 = low by omega,
      Avx2.qword_ofQwords _ _ small]
  revert place
  apply Avx2.eight_places
  · exact (half _ 0 (by omega) 0 (by omega)).trans (Avx2.dword_of_qword first 0).symm
  · exact (half _ 0 (by omega) 1 (by omega)).trans (Avx2.dword_of_qword first 1).symm
  · exact (half _ 1 (by omega) 0 (by omega)).trans (Avx2.dword_of_qword second 0).symm
  · exact (half _ 1 (by omega) 1 (by omega)).trans (Avx2.dword_of_qword second 1).symm
  · exact (half _ 2 (by omega) 0 (by omega)).trans (Avx2.dword_of_qword first 4).symm
  · exact (half _ 2 (by omega) 1 (by omega)).trans (Avx2.dword_of_qword first 5).symm
  · exact (half _ 3 (by omega) 0 (by omega)).trans (Avx2.dword_of_qword second 4).symm
  · exact (half _ 3 (by omega) 1 (by omega)).trans (Avx2.dword_of_qword second 5).symm

theorem dword_punpckhqdq (first second : Avx2.Register) (place : Nat) (inside : place < 8) :
    Avx2.dword (Avx2.punpckhqdq first second) place
      = Avx2.dword (if place / 2 % 2 = 0 then first else second) (place / 4 * 4 + 2 + place % 2) := by
  have half (at_ : Nat → BitVec 64) (k : Nat) (small : k < 4) (low : Nat) (bit : low < 2) :
      Avx2.dword (Avx2.ofQwords at_) (2 * k + low) = (at_ k).extractLsb' (32 * low) 32 := by
    rw [Avx2.dword_of_qword, show (2 * k + low) / 2 = k by omega, show (2 * k + low) % 2 = low by omega,
      Avx2.qword_ofQwords _ _ small]
  revert place
  apply Avx2.eight_places
  · exact (half _ 0 (by omega) 0 (by omega)).trans (Avx2.dword_of_qword first 2).symm
  · exact (half _ 0 (by omega) 1 (by omega)).trans (Avx2.dword_of_qword first 3).symm
  · exact (half _ 1 (by omega) 0 (by omega)).trans (Avx2.dword_of_qword second 2).symm
  · exact (half _ 1 (by omega) 1 (by omega)).trans (Avx2.dword_of_qword second 3).symm
  · exact (half _ 2 (by omega) 0 (by omega)).trans (Avx2.dword_of_qword first 6).symm
  · exact (half _ 2 (by omega) 1 (by omega)).trans (Avx2.dword_of_qword first 7).symm
  · exact (half _ 3 (by omega) 0 (by omega)).trans (Avx2.dword_of_qword second 6).symm
  · exact (half _ 3 (by omega) 1 (by omega)).trans (Avx2.dword_of_qword second 7).symm

/-- The rows become the columns, in each half of the registers: the word `j` at the place `i` comes from the register
`i % 4`, at the place `j` of the same half. -/
theorem transposed_spec (r0 r1 r2 r3 : Avx2.Register) :
    avx2_vectors.transposed (Array.make 4#usize [r0, r1, r2, r3]) ⦃ turned => ∃ t0 t1 t2 t3,
      turned = Array.make 4#usize [t0, t1, t2, t3] ∧ ∀ place, place < 8 →
        let from_ := [r0, r1, r2, r3].getD (place % 4) 0
        [Avx2.dword t0 place, Avx2.dword t1 place, Avx2.dword t2 place, Avx2.dword t3 place]
          = [Avx2.dword from_ (place / 4 * 4), Avx2.dword from_ (place / 4 * 4 + 1),
            Avx2.dword from_ (place / 4 * 4 + 2),
             Avx2.dword from_ (place / 4 * 4 + 3)] ⦄ := by
  unfold avx2_vectors.transposed
  simp only [read_place (length := 4#usize) [r0, r1, r2, r3] rfl 0#usize r0 rfl,
    read_place (length := 4#usize) [r0, r1, r2, r3] rfl 1#usize r1 rfl,
    read_place (length := 4#usize) [r0, r1, r2, r3] rfl 2#usize r2 rfl,
    read_place (length := 4#usize) [r0, r1, r2, r3] rfl 3#usize r3 rfl, bind_ok,
    core.core_arch.x86.avx2._mm256_unpacklo_epi32, core.core_arch.x86.avx2._mm256_unpackhi_epi32,
    core.core_arch.x86.avx2._mm256_unpacklo_epi64, core.core_arch.x86.avx2._mm256_unpackhi_epi64, WP.spec_ok]
  refine ⟨_, _, _, _, rfl, fun place inside => ?_⟩
  simp only [dword_punpcklqdq _ _ _ inside, dword_punpckhqdq _ _ _ inside]
  have low (at_ : Nat → Word) := Avx2.dword_ofDwords at_
  revert place
  apply Avx2.eight_places <;>
    simp [Avx2.punpckldq, Avx2.punpckhdq, low]

/-! ## The other order of the bytes -/

/-- The four bytes of a word, the other way round. -/
def swapped (word : Word) : Word :=
  (word.extractLsb' 0 8 ++ word.extractLsb' 8 8) ++ (word.extractLsb' 16 8 ++ word.extractLsb' 24 8)

theorem with_bytes_swapped_each (words : Avx2.Register) :
    avx2_vectors.with_bytes_swapped words ⦃ turned => Each turned fun place => swapped (Avx2.dword words place) ⦄ := by
  unfold avx2_vectors.with_bytes_swapped
  simp only [core.core_arch.x86.avx._mm256_set_epi64x, core.core_arch.x86.avx2._mm256_shuffle_epi8, bind_ok, WP.spec_ok]
  have chooses : ∀ place, place < 8 → ∀ more, more < 4 →
      let chosen := Avx2.byte (Avx2.setQwords (868365760874482187#i64).bv (289644378169868803#i64).bv
        (868365760874482187#i64).bv (289644378169868803#i64).bv) (4 * place + more)
      ¬ chosen &&& 0x80 = 0x80 ∧ 16 * ((4 * place + more) / 16) + (chosen &&& 0x0f).toNat = 4 * place + (3 - more) := by
    decide +kernel
  have bytes (place more : Nat) (inside : more < 4) :
      Avx2.byte words (4 * place + more) = (Avx2.dword words place).extractLsb' (8 * more) 8 := by
    apply BitVec.eq_of_getLsbD_eq
    intro bit small
    rw [Avx2.bit_of_byte _ _ _ _ inside small, BitVec.getLsbD_extractLsb']
    simp [small]
  intro place inside
  have picked (more : Nat) (small : more < 4) := chooses place inside more small
  rw [Avx2.pshufb, Avx2.dword_ofBytes _ _ inside, Avx2.fourBytes]
  have first := picked 0 (by omega)
  rw [Nat.add_zero] at first
  simp only [first.1, first.2, (picked 1 (by omega)).1, (picked 1 (by omega)).2, (picked 2 (by omega)).1,
    (picked 2 (by omega)).2, (picked 3 (by omega)).1, (picked 3 (by omega)).2, ite_false]
  rw [bytes _ _ (by omega), bytes _ _ (by omega), bytes _ _ (by omega), bytes _ _ (by omega)]
  rfl

theorem swapped_value (word : Word) : (swapped word).toNat = word.toNat % 256 * 2 ^ 24 + word.toNat / 2 ^ 8 % 256 * 2 ^
    16
    + word.toNat / 2 ^ 16 % 256 * 2 ^ 8 + word.toNat / 2 ^ 24 % 256 := by
  simp only [swapped, append_value, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  omega

/-- The bytes of a word whose bytes are turned round: from the lowest of the word. -/
theorem bytes_of_swapped (word : Word) : bigEndian 4 (swapped word).toNat
    = [word.toNat % 256, word.toNat / 2 ^ 8 % 256, word.toNat / 2 ^ 16 % 256, word.toNat / 2 ^ 24 % 256] := by
  rw [swapped_value]
  exact bigEndian_of_bytes _ _ _ _ (by omega) (by omega) (by omega) (by omega)

theorem swapped_twice (word : Word) : swapped (swapped word) = word := by
  apply BitVec.eq_of_toNat_eq
  have small := word.isLt
  have digits (b0 b1 b2 b3 : Nat) (s0 : b0 < 256) (s1 : b1 < 256) (s2 : b2 < 256) (s3 : b3 < 256) :
      let value := b0 * 2 ^ 24 + b1 * 2 ^ 16 + b2 * 2 ^ 8 + b3
      value % 256 = b3 ∧ value / 2 ^ 8 % 256 = b2 ∧ value / 2 ^ 16 % 256 = b1 ∧ value / 2 ^ 24 % 256 = b0 := by
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  have turned := digits (word.toNat % 256) (word.toNat / 2 ^ 8 % 256) (word.toNat / 2 ^ 16 % 256)
    (word.toNat / 2 ^ 24 % 256) (by omega) (by omega) (by omega) (by omega)
  dsimp only at turned
  rw [swapped_value, swapped_value, turned.1, turned.2.1, turned.2.2.1, turned.2.2.2]
  clear turned digits
  omega

/-! ## A value and its four words, the first byte the lowest -/

/-- The words of sixteen bytes read as one number. -/
def littleWord (number : BitVec 128) (word : Nat) : Word := number.extractLsb' (32 * word) 32

theorem bytes_of_littleWords (number : BitVec 128) :
    wordBytes [swapped (littleWord number 0), swapped (littleWord number 1), swapped (littleWord number 2),
      swapped (littleWord number 3)] = number.toLEBytes.map BitVec.toNat := by
  have word (place : Nat) : (littleWord number place).toNat = number.toNat / 2 ^ (32 * place) % 2 ^ 32 := by
    rw [littleWord, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  simp only [wordBytes, List.flatMap_cons, List.flatMap_nil, bytes_of_swapped, word, bytes_of_128_bits, List.range,
    List.range.loop, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem bytes_of_read (value : Array Std.U8 16#usize) :
    (core.num.U128.from_le_bytes value).bv.toLEBytes.map BitVec.toNat = byteValues value.val := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, rfl⟩ := sixteen_values value
  have number := sixteen_bytes_value b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
  change (core.num.U128.from_le_bytes _).bv.toNat = _ at number
  rw [bytes_of_128_bits, number]
  have digit (byte : Std.U8) (rest : Nat) : (byte.val + 256 * rest) % 256 = byte.val ∧ (byte.val + 256 * rest) / 256
    = rest := by
    have small : byte.val < 256 := byte.bv.isLt
    omega
  have last (byte : Std.U8) : byte.val % 256 = byte.val := Nat.mod_eq_of_lt byte.bv.isLt
  have power (k : Nat) : 2 ^ (8 * (k + 1)) = 256 * 2 ^ (8 * k) := by rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm]
  simp only [List.range, List.range.loop, List.map_cons, List.map_nil, byteValues, Array.make_val]
  simp only [show (2 : Nat) ^ 8 = 256 by rfl, power, ← Nat.div_div_eq_div_mul, digit, Nat.mul_zero, Nat.pow_zero,
    Nat.div_one, last]

/-- The words of a value, as the registers hold them. -/
def valueWords (value : Array Std.U8 16#usize) : List Word :=
  let number := (core.num.U128.from_le_bytes value).bv
  [swapped (littleWord number 0), swapped (littleWord number 1), swapped (littleWord number 2),
    swapped (littleWord number 3)]

theorem bytes_of_valueWords (value : Array Std.U8 16#usize) : wordBytes (valueWords value) = outputValues value :=
  (bytes_of_littleWords _).trans (bytes_of_read value)

/-! ## Loading -/

theorem load_two_spec (first second : Array Std.U8 16#usize) :
    avx2_vectors.load_two first second ⦃ both => ∀ word, word < 4 →
      Avx2.dword both word = littleWord (core.num.U128.from_le_bytes first).bv word ∧
      Avx2.dword both (4 + word) = littleWord (core.num.U128.from_le_bytes second).bv word ⦄ := by
  have shifted (bytes : Std.U128) : bytes >>> core.num.U64.BITS = ok ⟨bytes.bv >>> 64⟩ := rfl
  have halves (value : Array Std.U8 16#usize) : avx2_vectors.eight_byte_halves value
      = ok (Array.make 2#usize [⟨(core.num.U128.from_le_bytes value).bv.setWidth 64⟩,
          ⟨((core.num.U128.from_le_bytes value).bv >>> 64).setWidth 64⟩]) := by
    unfold avx2_vectors.eight_byte_halves
    simp only [lift, bind_ok, shifted, core.num.U64.cast_signed]
    rfl
  have read (a b : Std.I64) : Array.index_usize (Array.make 2#usize [a, b]) 0#usize = ok a ∧
      Array.index_usize (Array.make 2#usize [a, b]) 1#usize = ok b := ⟨rfl, rfl⟩
  unfold avx2_vectors.load_two
  simp only [halves, bind_ok, (read _ _).1, (read _ _).2, core.core_arch.x86.avx._mm256_set_epi64x, WP.spec_ok]
  have low (number : BitVec 128) (bit : Nat) (small : bit < 2) :
      (number.setWidth 64).extractLsb' (32 * bit) 32 = littleWord number bit := by
    apply BitVec.eq_of_getLsbD_eq
    intro place inside
    simp [littleWord, inside, show 32 * bit + place < 64 by omega]
  have high (number : BitVec 128) (bit : Nat) (small : bit < 2) :
      ((number >>> 64).setWidth 64).extractLsb' (32 * bit) 32 = littleWord number (2 + bit) := by
    apply BitVec.eq_of_getLsbD_eq
    intro place inside
    simp [littleWord, inside, show 32 * bit + place < 64 by
      omega, show 64 + (32 * bit + place) = 32 * (2 + bit) + place by omega]
  have part (at_ : Nat → BitVec 64) (place : Nat) (inside : place < 8) :
      Avx2.dword (Avx2.ofQwords at_) place = (at_ (place / 2)).extractLsb' (32 * (place % 2)) 32 := by
    rw [Avx2.dword_of_qword, Avx2.qword_ofQwords _ _ (by omega)]
  intro word inside
  rw [Avx2.setQwords, part _ word (by omega), part _ (4 + word) (by omega)]
  rcases (by omega : word = 0 ∨ word = 1 ∨ word = 2 ∨ word = 3) with rfl | rfl | rfl | rfl
  · exact ⟨low _ 0 (by omega), low _ 0 (by omega)⟩
  · exact ⟨low _ 1 (by omega), low _ 1 (by omega)⟩
  · exact ⟨high _ 0 (by omega), high _ 0 (by omega)⟩
  · exact ⟨high _ 1 (by omega), high _ 1 (by omega)⟩

theorem eight_elements {item : Type} (values : Array item 8#usize) :
    ∃ v0 v1 v2 v3 v4 v5 v6 v7, values = Array.make 8#usize [v0, v1, v2, v3, v4, v5, v6, v7] := by
  have length : values.val.length = 8 := by simp
  match list : values.val, length with
  | [v0, v1, v2, v3, v4, v5, v6, v7], _ =>
    refine ⟨v0, v1, v2, v3, v4, v5, v6, v7, ?_⟩
    apply Aeneas.Std.Array.ext
    rw [list, Array.make_val]

/-- **Eight values loaded**: the registers hold the bytes of each at its place. -/
theorem load_values_spec (values : Array Value 8#usize) :
    avx2_vectors.load_values values ⦃ registers => ∀ place, place < 8 → ∀ value : Value,
      values.val[place]? = some value →
      valueAt registers place = outputValues value ⦄ := by
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, rfl⟩ := eight_elements values
  unfold avx2_vectors.load_values
  have read (place : Std.Usize) (value : Array Std.U8 16#usize) :=
    read_place (length := 8#usize) [v0, v1, v2, v3, v4, v5, v6, v7] rfl place value
  simp only [read 0#usize v0 rfl, read 1#usize v1 rfl, read 2#usize v2 rfl, read 3#usize v3 rfl, read 4#usize v4 rfl,
    read 5#usize v5 rfl, read 6#usize v6 rfl, read 7#usize v7 rfl, bind_ok]
  apply WP.spec_bind (load_two_spec v0 v4); intro m0 m0_is
  apply WP.spec_bind (with_bytes_swapped_each m0); intro r0 r0_is
  apply WP.spec_bind (load_two_spec v1 v5); intro m1 m1_is
  apply WP.spec_bind (with_bytes_swapped_each m1); intro r1 r1_is
  apply WP.spec_bind (load_two_spec v2 v6); intro m2 m2_is
  apply WP.spec_bind (with_bytes_swapped_each m2); intro r2 r2_is
  apply WP.spec_bind (load_two_spec v3 v7); intro m3 m3_is
  apply WP.spec_bind (with_bytes_swapped_each m3); intro r3 r3_is
  apply WP.spec_mono (transposed_spec r0 r1 r2 r3)
  rintro _ ⟨t0, t1, t2, t3, rfl, turned⟩ place inside value value_is
  rw [← bytes_of_valueWords]
  refine congrArg wordBytes ((turned place inside).trans ?_)
  have row (register loaded : Avx2.Register) (low high : Array Std.U8 16#usize)
      (loaded_is : ∀ word, word < 4 → Avx2.dword loaded word = littleWord (core.num.U128.from_le_bytes low).bv word ∧
        Avx2.dword loaded (4 + word) = littleWord (core.num.U128.from_le_bytes high).bv word)
      (register_is : Each register fun place => swapped (Avx2.dword loaded place)) :
      [Avx2.dword register 0, Avx2.dword register 1, Avx2.dword register 2, Avx2.dword register 3] = valueWords low ∧
      [Avx2.dword register 4, Avx2.dword register 5, Avx2.dword register 6, Avx2.dword register 7] = valueWords high :=
        by
    simp only [register_is _ (by omega : 0 < 8), register_is _ (by omega : 1 < 8), register_is _ (by omega : 2 < 8),
      register_is _ (by omega : 3 < 8), register_is _ (by omega : 4 < 8), register_is _ (by omega : 5 < 8),
      register_is _ (by omega : 6 < 8), register_is _ (by omega : 7 < 8), (loaded_is 0 (by omega)).1,
        (loaded_is 1 (by omega)).1,
      (loaded_is 2 (by omega)).1, (loaded_is 3 (by omega)).1, (loaded_is 0 (by omega)).2, (loaded_is 1 (by omega)).2,
      (loaded_is 2 (by omega)).2, (loaded_is 3 (by omega)).2, valueWords, and_self]
  rcases (by omega : place = 0 ∨ place = 1 ∨ place = 2 ∨ place = 3 ∨ place = 4 ∨ place = 5 ∨ place = 6 ∨ place = 7)
    with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases value_is
  · exact (row r0 m0 v0 v4 m0_is r0_is).1
  · exact (row r1 m1 v1 v5 m1_is r1_is).1
  · exact (row r2 m2 v2 v6 m2_is r2_is).1
  · exact (row r3 m3 v3 v7 m3_is r3_is).1
  · exact (row r0 m0 v0 v4 m0_is r0_is).2
  · exact (row r1 m1 v1 v5 m1_is r1_is).2
  · exact (row r2 m2 v2 v6 m2_is r2_is).2
  · exact (row r3 m3 v3 v7 m3_is r3_is).2

/-! ## Writing -/

theorem bytes_of_halves_stored (r : Avx2.Register) (half : Nat) :
    ((Avx2.qword r (2 * half)).setWidth 128 ||| (Avx2.qword r (2 * half + 1)).setWidth 128 <<< 64).toLEBytes.map
      BitVec.toNat
      = wordBytes [swapped (Avx2.dword r (4 * half)), swapped (Avx2.dword r (4 * half + 1)),
          swapped (Avx2.dword r (4 * half + 2)), swapped (Avx2.dword r (4 * half + 3))] := by
  rw [← bytes_of_littleWords]
  have word (place : Nat) (small : place < 4) : littleWord ((Avx2.qword r (2 * half)).setWidth 128
      ||| (Avx2.qword r (2 * half + 1)).setWidth 128 <<< 64) place = Avx2.dword r (4 * half + place) := by
    apply BitVec.eq_of_getLsbD_eq
    intro bit low
    simp only [littleWord, Avx2.qword, Avx2.dword, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or,
      BitVec.getLsbD_setWidth,
      BitVec.getLsbD_shiftLeft, low, decide_true, Bool.true_and]
    by_cases first : 32 * place + bit < 64
    · simp only [first, show 32 * place + bit < 128 by omega, decide_true, Bool.true_and, Bool.not_true, Bool.false_and,
        Bool.and_false, Bool.or_false]
      congr 1; omega
    · simp only [first, show 32 * place + bit < 128 by omega, show 32 * place + bit - 64 < 128 by omega,
        show 32 * place + bit - 64 < 64 by omega, decide_true, decide_false, Bool.true_and, Bool.not_false,
        Bool.false_and, Bool.false_or]
      congr 1; omega
  have first := word 0 (by omega)
  rw [first, word 1 (by omega), word 2 (by omega), word 3 (by omega), Nat.add_zero]

theorem store_two_spec (words : Avx2.Register) :
    avx2_vectors.store_two words ⦃ both => ∃ first second, both = Array.make 2#usize [first, second] ∧
      outputValues first = wordBytes [swapped (Avx2.dword words 0), swapped (Avx2.dword words 1),
        swapped (Avx2.dword words 2), swapped (Avx2.dword words 3)] ∧
      outputValues second = wordBytes [swapped (Avx2.dword words 4), swapped (Avx2.dword words 5),
        swapped (Avx2.dword words 6), swapped (Avx2.dword words 7)] ⦄ := by
  have joined (low high : Std.I64) : avx2_vectors.value_of_halves low high ⦃ value =>
      outputValues value = (low.bv.setWidth 128 ||| high.bv.setWidth 128 <<< 64).toLEBytes.map BitVec.toNat ⦄ := by
    have shifted (half : Std.U128) : half <<< core.num.U64.BITS = ok ⟨half.bv <<< 64⟩ := rfl
    unfold avx2_vectors.value_of_halves
    simp only [lift, bind_ok, core.num.I64.cast_unsigned, shifted, WP.spec_ok]
    simp only [outputValues, core.num.U128.to_le_bytes, Array.from_val, byteValues, List.map_map]
    rfl
  have part (index : Std.I32) (place : Nat) (inside : place < 4)
    (index_is : ((immediateByte index).extractLsb' 0 2).toNat = place) :
      core.core_arch.x86_64.avx._mm256_extract_epi64 index words = ok ⟨Avx2.qword words place⟩ := by
    rw [core.core_arch.x86_64.avx._mm256_extract_epi64, Avx2.extractQword, index_is, Nat.mul_comm]
    congr 2
  unfold avx2_vectors.store_two
  simp only [part 0#i32 0 (by omega) (by decide), part 1#i32 1 (by omega) (by decide),
    part 2#i32 2 (by omega) (by decide),
    part 3#i32 3 (by omega) (by decide), bind_ok]
  apply WP.spec_bind (joined _ _); intro first first_is
  apply WP.spec_bind (joined _ _); intro second second_is
  simp only [WP.spec_ok]
  exact ⟨first, second, rfl, first_is.trans (bytes_of_halves_stored words 0),
    second_is.trans (bytes_of_halves_stored words 1)⟩

/-- **Eight values written**: the bytes of each are those that the registers hold at its place. -/
theorem store_values_spec (registers : Array Avx2.Register 4#usize) :
    avx2_vectors.store_values registers ⦃ values => ∀ place, place < 8 →
      (values.val[place]?).map outputValues = some (valueAt registers place) ⦄ := by
  obtain ⟨r0, r1, r2, r3, rfl⟩ := four_elements registers
  unfold avx2_vectors.store_values
  apply WP.spec_bind (transposed_spec r0 r1 r2 r3)
  rintro _ ⟨t0, t1, t2, t3, rfl, turned⟩
  have read (place : Std.Usize) (value : Avx2.Register) :=
    read_place (length := 4#usize) [t0, t1, t2, t3] rfl place value
  have read_two (a b : Array Std.U8 16#usize) : Array.index_usize (Array.make 2#usize [a, b]) 0#usize = ok a ∧
      Array.index_usize (Array.make 2#usize [a, b]) 1#usize = ok b := ⟨rfl, rfl⟩
  simp only [read 0#usize t0 rfl, read 1#usize t1 rfl, read 2#usize t2 rfl, read 3#usize t3 rfl, bind_ok]
  apply WP.spec_bind (with_bytes_swapped_each t0); intro s0 s0_is
  apply WP.spec_bind (store_two_spec s0); rintro _ ⟨v0, v4, rfl, v0_is, v4_is⟩
  simp only [(read_two _ _).1, (read_two _ _).2, bind_ok]
  apply WP.spec_bind (with_bytes_swapped_each t1); intro s1 s1_is
  apply WP.spec_bind (store_two_spec s1); rintro _ ⟨v1, v5, rfl, v1_is, v5_is⟩
  simp only [(read_two _ _).1, (read_two _ _).2, bind_ok]
  apply WP.spec_bind (with_bytes_swapped_each t2); intro s2 s2_is
  apply WP.spec_bind (store_two_spec s2); rintro _ ⟨v2, v6, rfl, v2_is, v6_is⟩
  simp only [(read_two _ _).1, (read_two _ _).2, bind_ok]
  apply WP.spec_bind (with_bytes_swapped_each t3); intro s3 s3_is
  apply WP.spec_bind (store_two_spec s3); rintro _ ⟨v3, v7, rfl, v3_is, v7_is⟩
  simp only [(read_two _ _).1, (read_two _ _).2, bind_ok, WP.spec_ok]
  have column (place : Nat) (inside : place < 8) := turned place inside
  simp only [List.cons.injEq, and_true] at column
  have c0 := column 0 (by omega)
  have c1 := column 1 (by omega)
  have c2 := column 2 (by omega)
  have c3 := column 3 (by omega)
  have c4 := column 4 (by omega)
  have c5 := column 5 (by omega)
  have c6 := column 6 (by omega)
  have c7 := column 7 (by omega)
  simp only [s0_is _ (by omega : 0 < 8), s0_is _ (by omega : 1 < 8), s0_is _ (by omega : 2 < 8),
    s0_is _ (by omega : 3 < 8),
    s0_is _ (by omega : 4 < 8), s0_is _ (by omega : 5 < 8), s0_is _ (by omega : 6 < 8), s0_is _ (by omega : 7 < 8),
    swapped_twice, c0, c1, c2, c3, c4, c5, c6, c7] at v0_is v4_is
  simp only [s1_is _ (by omega : 0 < 8), s1_is _ (by omega : 1 < 8), s1_is _ (by omega : 2 < 8),
    s1_is _ (by omega : 3 < 8),
    s1_is _ (by omega : 4 < 8), s1_is _ (by omega : 5 < 8), s1_is _ (by omega : 6 < 8), s1_is _ (by omega : 7 < 8),
    swapped_twice, c0, c1, c2, c3, c4, c5, c6, c7] at v1_is v5_is
  simp only [s2_is _ (by omega : 0 < 8), s2_is _ (by omega : 1 < 8), s2_is _ (by omega : 2 < 8),
    s2_is _ (by omega : 3 < 8),
    s2_is _ (by omega : 4 < 8), s2_is _ (by omega : 5 < 8), s2_is _ (by omega : 6 < 8), s2_is _ (by omega : 7 < 8),
    swapped_twice, c0, c1, c2, c3, c4, c5, c6, c7] at v2_is v6_is
  simp only [s3_is _ (by omega : 0 < 8), s3_is _ (by omega : 1 < 8), s3_is _ (by omega : 2 < 8),
    s3_is _ (by omega : 3 < 8),
    s3_is _ (by omega : 4 < 8), s3_is _ (by omega : 5 < 8), s3_is _ (by omega : 6 < 8), s3_is _ (by omega : 7 < 8),
    swapped_twice, c0, c1, c2, c3, c4, c5, c6, c7] at v3_is v7_is
  apply Avx2.eight_places
  · exact congrArg some v0_is
  · exact congrArg some v1_is
  · exact congrArg some v2_is
  · exact congrArg some v3_is
  · exact congrArg some v4_is
  · exact congrArg some v5_is
  · exact congrArg some v6_is
  · exact congrArg some v7_is

end ShrincsProofs.Rust.Avx2Values
