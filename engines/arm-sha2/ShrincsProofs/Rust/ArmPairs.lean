/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

Four parents at once, in four trees (`hash_four_pairs` of `src/arm_hashes.rs`, `ends_of_four` of `src/arm_tweakable.rs`),
as Aeneas translated it.
-/
import ShrincsProofs.Rust.ArmGroups

open Aeneas Aeneas.Std Result
open ShrincsProofs.Spec ShrincsProofs.Spec.Sha256 ShrincsProofs.Spec.Instructions
open ShrincsProofs.Rust.Sha256 ShrincsProofs.Rust.Chunks ShrincsProofs.Rust.Copies ShrincsProofs.Rust.Loops
open ShrincsProofs.Rust.ArmRounds ShrincsProofs.Rust.ArmValues ShrincsProofs.Rust.ArmHashes
open ShrincsProofs.Rust.ArmMessages ShrincsProofs.Rust.ArmNodes ShrincsProofs.Rust.ArmVectors ShrincsProofs.Rust.ArmGroups
open ShrincsProofs.Rust.TweakableHashes ShrincsProofs.Rust.Tails ShrincsProofs.Rust.RoundsByNumber ShrincsProofs.Rust.Bytes

namespace ShrincsProofs.Rust.ArmPairs

open bitcoin2050_shrincs

theorem length_in_bits_spec (tailBytes : Std.Usize) (few : tailBytes.val < 2 ^ 20) :
    arm_hashes.length_in_bits tailBytes ⦃ length => length.val = 8 * (64 + tailBytes.val) ⦄ := by
  have block_size : params.SHA256_BLOCK_SIZE_BYTES.val = 64 := by simp [params.SHA256_BLOCK_SIZE_BYTES]
  have eight : arm_hashes.BITS_PER_BYTE.val = 8 := by simp [arm_hashes.BITS_PER_BYTE]
  unfold arm_hashes.length_in_bits
  step as ⟨ total, total_is ⟩
  step as ⟨ bits, bits_is ⟩
  rw [UScalar.cast_val_eq, bits_is, total_is, block_size, eight]
  simp only [UScalarTy.U32_numBits_eq]
  omega

/-- The register at each place of an array of four. -/
theorem value_at (v0 v1 v2 v3 : Arm.Register) (lane : Nat) (low : lane < 4) :
    (Array.make 4#usize [v0, v1, v2, v3]).val[lane]? = some ([v0, v1, v2, v3].getD lane 0) := by
  rw [Array.make_val]
  rcases (by omega : lane = 0 ∨ lane = 1 ∨ lane = 2 ∨ lane = 3) with rfl | rfl | rfl | rfl <;> rfl

/-- **`H` on four pairs at once**, each under the end of its address. -/
theorem hash_four_pairs_spec (self : arm_hashes.Head) (start : HashWords) (first : List Nat)
    (good : HeadOf start first self) (first_length : first.length = 16) (group : arm_hashes.Group)
    (word4 indexWords : Arm.Register) (group_good : GroupOf self word4 group) (lefts rights : Array Arm.Register 4#usize)
    (tails : Nat → List Nat)
    (tails_are : ∀ (lane : Nat) (left right : Arm.Register), lane < 4 → lefts.val[lane]? = some left →
      rights.val[lane]? = some right → tails lane
      = first ++ (bigEndian 4 (Arm.word word4 lane).toNat ++ bigEndian 2 (highHalf (Arm.word indexWords lane)).toNat)
          ++ (registerBytes left ++ registerBytes right)) :
    arm_hashes.Head.hash_four_pairs self group indexWords (Array.make 2#usize [lefts, rights]) ⦃ outputs =>
      ∀ place output, outputs.val[place]? = some output → registerBytes output = tailHash start (tails place) ⦄ := by
  have hash_bytes : params.HASH_SIZE_BYTES.val = 16 := hash_size
  have address_bytes : params.ADDRESS_SIZE_BYTES.val = 22 := address_size
  obtain ⟨v0, v1, v2, v3, rfl⟩ := four_elements lefts
  obtain ⟨r0, r1, r2, r3, rfl⟩ := four_elements rights
  let left (lane : Nat) : Arm.Register := [v0, v1, v2, v3].getD lane 0
  let right (lane : Nat) : Arm.Register := [r0, r1, r2, r3].getD lane 0
  have lefts_there : Array.index_usize (Array.make 2#usize [Array.make 4#usize [v0, v1, v2, v3],
      Array.make 4#usize [r0, r1, r2, r3]]) 0#usize = ok (Array.make 4#usize [v0, v1, v2, v3]) := array_read _ _ _ rfl
  have rights_there : Array.index_usize (Array.make 2#usize [Array.make 4#usize [v0, v1, v2, v3],
      Array.make 4#usize [r0, r1, r2, r3]]) 1#usize = ok (Array.make 4#usize [r0, r1, r2, r3]) := array_read _ _ _ rfl
  unfold arm_hashes.Head.hash_four_pairs
  simp only [lefts_there, rights_there, bind_ok]
  apply WP.spec_bind (transposed_spec v0 v1 v2 v3)
  intro turned turned_are
  apply WP.spec_bind (transposed_spec r0 r1 r2 r3)
  intro turnedRight turnedRight_are
  obtain ⟨t0, t0_is, t0_words⟩ := turned_are 0 (by omega)
  obtain ⟨t1, t1_is, t1_words⟩ := turned_are 1 (by omega)
  obtain ⟨t2, t2_is, t2_words⟩ := turned_are 2 (by omega)
  obtain ⟨t3, t3_is, t3_words⟩ := turned_are 3 (by omega)
  obtain ⟨u0, u0_is, u0_words⟩ := turnedRight_are 0 (by omega)
  obtain ⟨u1, u1_is, u1_words⟩ := turnedRight_are 1 (by omega)
  obtain ⟨u2, u2_is, u2_words⟩ := turnedRight_are 2 (by omega)
  obtain ⟨u3, u3_is, u3_words⟩ := turnedRight_are 3 (by omega)
  simp only [array_read turned 0#usize t0 t0_is, array_read turned 1#usize t1 t1_is, array_read turned 2#usize t2 t2_is,
    array_read turned 3#usize t3 t3_is, array_read turnedRight 0#usize u0 u0_is, array_read turnedRight 1#usize u1 u1_is,
    array_read turnedRight 2#usize u2 u2_is, array_read turnedRight 3#usize u3 u3_is, bind_ok]
  apply WP.spec_bind (with_high_halves_each indexWords t0); intro word5 word5_is
  apply WP.spec_bind (straddling_each t0 t1); intro word6 word6_is
  apply WP.spec_bind (straddling_each t1 t2); intro word7 word7_is
  apply WP.spec_bind (straddling_each t2 t3); intro word8 word8_is
  apply WP.spec_bind (straddling_each t3 u0); intro word9 word9_is
  apply WP.spec_bind (straddling_each u0 u1); intro word10 word10_is
  apply WP.spec_bind (straddling_each u1 u2); intro word11 word11_is
  apply WP.spec_bind (transposed_spec word8 word9 word10 word11); intro words8 words8_are
  apply WP.spec_bind (straddling_each u2 u3); intro word12 word12_is
  apply WP.spec_bind padding_word_spec; intro paddingWord paddingWord_is
  apply WP.spec_bind (repeated_each paddingWord); intro padding padding_is
  apply WP.spec_bind (straddling_each u3 padding); intro word13 word13_is
  apply WP.spec_bind zero_each; intro none none_is
  step as ⟨ both, both_is ⟩
  step as ⟨ tail, tail_is ⟩
  have tail_value : tail.val = 54 := by omega
  apply WP.spec_bind (length_in_bits_spec tail (by omega)); intro length length_is
  apply WP.spec_bind (repeated_each length); intro word15 word15_is
  apply WP.spec_bind (transposed_spec word12 word13 none word15); intro words12 words12_are
  apply finish_four_spec self start first good group word4 word5 word6 word7 group_good words8 words12 tails
  intro lane third fourth low third_is fourth_is
  obtain ⟨other, other_is, third_words⟩ := words8_are lane low
  rw [third_is] at other_is
  cases other_is
  obtain ⟨other, other_is, fourth_words⟩ := words12_are lane low
  rw [fourth_is] at other_is
  cases other_is
  have turnLeft {turned : Arm.Register} {place : Nat} := transposed_word (turned := turned) (place := place) left ⟨rfl, rfl, rfl, rfl⟩
  have turnRight {turned : Arm.Register} {place : Nat} := transposed_word (turned := turned) (place := place) right ⟨rfl, rfl, rfl, rfl⟩
  have length_word : length.bv.toNat = 8 * (64 + 54) := by rw [← tail_value, ← length_is]; rfl
  refine (words_of_wordBytes _ rfl).symm.trans (congrArg blockWords ?_)
  have first_bytes : wordBytes (Arm.words self.words) = first := good.words_are
  rw [tails_are lane (left lane) (right lane) low (value_at _ _ _ _ lane low) (value_at _ _ _ _ lane low),
    pair_block first _ _ _ first_length (by simp [bigEndian_length]) (registerBytes_length _) (registerBytes_length _),
    third_words, fourth_words, wordBytes_append, first_bytes, word5_is lane low, word6_is lane low, word7_is lane low,
    word8_is lane low, word9_is lane low, word10_is lane low, word11_is lane low, word12_is lane low, word13_is lane low,
    none_is lane low, word15_is lane low]
  beta_reduce
  rw [padding_is lane low]
  beta_reduce
  rw [paddingWord_is, turnLeft t0_words lane low, turnLeft t1_words lane low, turnLeft t2_words lane low,
    turnLeft t3_words lane low, turnRight u0_words lane low, turnRight u1_words lane low, turnRight u2_words lane low,
    turnRight u3_words lane low, registerBytes_halves (left lane), registerBytes_halves (right lane)]
  simp only [List.cons_append, List.nil_append, wordBytes_cons, bytes_of_joined, bigEndian_two, length_word]
  congr 1

/-! ## The ends of four addresses -/

theorem shifted_right_each (words : Arm.Register) (bits : Std.U8) (few : bits.val < 32) :
    arm_vectors.shifted_right words bits ⦃ shifted => Each shifted fun place => Arm.word words place >>> bits.val ⦄ := by
  have shift_back (shift : Std.I32) (shift_is : shift.val = -(bits.val : Int)) :
      (shift.bv.extractLsb' 0 8).toInt = -(bits.val : Int) := by
    have bv_is : shift.bv = BitVec.ofInt 32 (-(bits.val : Int)) := by
      apply BitVec.eq_of_toInt_eq
      rw [show shift.bv.toInt = -(bits.val : Int) from shift_is, BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
    have each : ∀ count : Fin 32, ((BitVec.ofInt 32 (-(count.val : Int))).extractLsb' 0 8).toInt = -(count.val : Int) := by
      decide
    rw [bv_is]
    exact each ⟨bits.val, few⟩
  unfold arm_vectors.shifted_right I32.Insts.CoreConvertFromU8.from
  simp only [bind_ok]
  have given_is : (⟨bits.bv.zeroExtend 32⟩ : Std.I32).val = (bits.val : Int) := by
    show (bits.bv.zeroExtend 32).toInt = (bits.bv.toNat : Int)
    have small : bits.bv.toNat < 32 := few
    rw [BitVec.toInt_eq_toNat_of_lt (by rw [BitVec.toNat_setWidth]; omega), BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  step as ⟨ shift, shift_is ⟩
  rw [given_is] at shift_is
  simp only [core.core_arch.arm_shared.neon.generated.vdupq_n_s32, core.core_arch.arm_shared.neon.generated.vshlq_u32,
    bind_ok, WP.spec_ok]
  intro place inside
  have back := shift_back shift shift_is
  rw [Arm.ushl, Arm.word_ofWords _ _ inside, Arm.dupWord, Arm.word_ofWords _ _ inside]
  dsimp only
  rw [back]
  by_cases none : bits.val = 0
  · simp [none]
  · rw [ite_eq_right (by omega)]
    simp

/-- The end of an address, in two halves: the height and the index of a node. -/
theorem ends_of_four_spec (height : Std.U32) (indexes : Arm.Register) (low : height.val < 2 ^ 16) :
    arm_tweakable.ends_of_four height indexes ⦃ ends => ∃ word4 indexWords, ends = Array.make 2#usize [word4, indexWords] ∧
      ∀ place, place < 4 → bigEndian 4 (Arm.word word4 place).toNat ++ bigEndian 2 (highHalf (Arm.word indexWords place)).toNat
        = bigEndian 2 height.val ++ bigEndian 4 (Arm.word indexes place).toNat ⦄ := by
  have sixteen : arm_tweakable.HIGH_HALF.val = 16 := by simp [arm_tweakable.HIGH_HALF]
  have size : U32.size = 2 ^ 32 := by simp [U32.size, U32.numBits]
  unfold arm_tweakable.ends_of_four
  step as ⟨ raised, raised_is ⟩
  rw [sixteen, Nat.shiftLeft_eq, size, Nat.mod_eq_of_lt (by omega)] at raised_is
  apply WP.spec_bind (repeated_each raised); intro heights heights_are
  simp only [arm_vectors.high_halves, arm_vectors.low_halves_raised,
    core.core_arch.arm_shared.neon.generated.vshrq_n_u32, core.core_arch.arm_shared.neon.generated.vshlq_n_u32, bind_ok]
  apply WP.spec_bind (sum_each _ _); intro word4 word4_is
  rw [WP.spec_ok]
  refine ⟨_, _, rfl, fun place inside => ?_⟩
  have sixteen_bits : immediate 16#i32 = 16 := by decide
  have index_small := (Arm.word indexes place).isLt
  have raised_word : raised.bv.toNat = height.val * 2 ^ 16 := raised_is
  have word4_value : (Arm.word word4 place).toNat = height.val * 2 ^ 16 + (Arm.word indexes place).toNat / 2 ^ 16 := by
    rw [word4_is place inside]
    beta_reduce
    rw [heights_are place inside, Arm.ushrWords, Arm.word_ofWords _ _ inside, sixteen_bits,
      BitVec.toNat_add, BitVec.toNat_ushiftRight, raised_word, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]
  have low_part : (highHalf (Arm.word (Arm.shl indexes (immediate 16#i32)) place)).toNat
      = (Arm.word indexes place).toNat % 2 ^ 16 := by
    rw [word_shl _ _ _ inside, sixteen_bits, highHalf, BitVec.extractLsb'_toNat, BitVec.toNat_shiftLeft,
      Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega
  rw [word4_value, low_part, bigEndian_halves _ _ (by omega) low, List.append_assoc,
    ← bigEndian_halves _ _ (by omega) (by omega)]
  congr 2
  omega

end ShrincsProofs.Rust.ArmPairs
