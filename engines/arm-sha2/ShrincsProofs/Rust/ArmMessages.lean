/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

The blocks that the whole constructions write in registers (`src/arm_vectors.rs`, `src/arm_hashes.rs`), as Aeneas
translated it. An address has 22 bytes: what follows it starts in the middle of a word, and the crate moves it there by
halves of a word. What registers hold is said here as the bytes of the message.
-/
import ShrincsProofs.Rust.Addresses
import ShrincsProofs.Rust.ArmHashes

open Aeneas Aeneas.Std Result
open ShrincsProofs.Spec ShrincsProofs.Spec.Sha256 ShrincsProofs.Spec.Instructions
open ShrincsProofs.Rust.Sha256 ShrincsProofs.Rust.Chunks ShrincsProofs.Rust.Copies ShrincsProofs.Rust.Loops
open ShrincsProofs.Rust.ArmLanes ShrincsProofs.Rust.ArmRounds ShrincsProofs.Rust.ArmValues
open ShrincsProofs.Rust.ArmHashes ShrincsProofs.Rust.Addresses ShrincsProofs.Rust.Bytes

namespace ShrincsProofs.Rust.ArmMessages

open bitcoin2050_shrincs

/-! ## Halves of words -/

/-- The bytes of a register whose halves of words are in the order of the message. -/
def halfBytes (register : Arm.Register) : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7].flatMap fun place => bigEndian 2 (Arm.halfword register place).toNat

/-- The halves of a word, by their number in the register. -/
theorem halves_of_word (register : Arm.Register) (place : Nat) :
    (Arm.halfword register (2 * place)).toNat = (Arm.word register place).toNat % 2 ^ 16 ∧
    (Arm.halfword register (2 * place + 1)).toNat = (Arm.word register place).toNat / 2 ^ 16 := by
  rw [halfword_value, halfword_value, word_value, show 16 * (2 * place) = 32 * place by omega,
    show 16 * (2 * place + 1) = 32 * place + 16 by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul]
  omega

theorem turned_halves (register : Arm.Register) (place : Nat) (inside : place < 4) :
    (Arm.word (Arm.rev32Halfwords register) place).toNat = (Arm.halfword register (2 * place)).toNat * 2 ^ 16
      + (Arm.halfword register (2 * place + 1)).toNat := by
  rw [Arm.rev32Halfwords, Arm.word_ofWords _ _ inside, append_value]

/-- The words of a register whose halves are turned round. -/
theorem registerBytes_of_halves (register : Arm.Register) :
    registerBytes (Arm.rev32Halfwords register) = halfBytes register := by
  have small (place : Nat) : (Arm.halfword register place).toNat < 2 ^ 16 := (Arm.halfword register place).isLt
  simp only [registerBytes, wordBytes, Arm.words, List.flatMap_cons, List.flatMap_nil, List.append_nil, halfBytes,
    turned_halves _ 0 (by omega), turned_halves _ 1 (by omega), turned_halves _ 2 (by omega),
    turned_halves _ 3 (by omega), bigEndian_halves _ _ (small _) (small _), List.append_assoc]

theorem halfBytes_of_words (register : Arm.Register) :
    halfBytes (Arm.rev32Halfwords register) = registerBytes register := by
  rw [← registerBytes_of_halves]
  congr 1
  apply Arm.register_ext
  have same (place : Nat) (inside : place < 4) :
      Arm.word (Arm.rev32Halfwords (Arm.rev32Halfwords register)) place = Arm.word register place := by
    apply BitVec.eq_of_toNat_eq
    have small := (Arm.word register place).isLt
    obtain ⟨low, high⟩ := halves_of_word (Arm.rev32Halfwords register) place
    obtain ⟨first_low, first_high⟩ := halves_of_word register place
    rw [turned_halves _ _ inside, low, high, turned_halves _ _ inside, first_low, first_high]
    omega
  simp only [Arm.words, same 0 (by omega), same 1 (by omega), same 2 (by omega), same 3 (by omega)]

theorem halves_of_spec (register : Arm.Register) :
    arm_vectors.halves_of register ⦃ halves => halfBytes halves = registerBytes register ⦄ := by
  unfold arm_vectors.halves_of
  simp only [core.core_arch.arm_shared.neon.generated.vreinterpretq_u16_u32,
    core.core_arch.arm_shared.neon.generated.vrev32q_u16, bind_ok, WP.spec_ok]
  exact halfBytes_of_words register

/-- The halves after a move by five: three of the register before, then five of the one after. -/
theorem halfword_ext (before after : Arm.Register) (place : Nat) (inside : place < 8) :
    Arm.halfword (Arm.ext before after 10) place
      = if place < 3 then Arm.halfword before (5 + place) else Arm.halfword after (place - 3) := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit small
  by_cases low : place < 3
  · rw [ite_eq_left low]
    simp only [Arm.halfword, Arm.ext, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [small, show 16 * place + bit < 128 by omega,
      show 80 + (16 * place + bit) = 16 * (5 + place) + bit by omega,
      show 16 * (5 + place) + bit < 128 by omega]
  · rw [ite_eq_right low]
    simp only [Arm.halfword, Arm.ext, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [small, show 16 * place + bit < 128 by omega, show ¬ 80 + (16 * place + bit) < 128 by omega,
      show 80 + (16 * place + bit) - 128 = 16 * (place - 3) + bit by omega]

/-- **The words that start in the middle of one register**: its last six bytes, then ten of the next one. -/
theorem joined_spec (before after : Arm.Register) :
    arm_vectors.joined before after ⦃ words =>
      registerBytes words = (halfBytes before).drop 10 ++ (halfBytes after).take 10 ⦄ := by
  unfold arm_vectors.joined
  have moved : 2 * immediate 5#i32 = 10 := by decide
  simp only [core.core_arch.arm_shared.neon.generated.vextq_u16, core.core_arch.arm_shared.neon.generated.vrev32q_u16,
    core.core_arch.arm_shared.neon.generated.vreinterpretq_u32_u16, bind_ok, WP.spec_ok, moved]
  rw [registerBytes_of_halves]
  simp only [halfBytes, List.flatMap_cons, List.flatMap_nil, bigEndian_two, halfword_ext _ _ _ (by omega : 0 < 8),
    halfword_ext _ _ _ (by omega : 1 < 8), halfword_ext _ _ _ (by omega : 2 < 8), halfword_ext _ _ _ (by omega : 3 < 8),
    halfword_ext _ _ _ (by omega : 4 < 8), halfword_ext _ _ _ (by omega : 5 < 8), halfword_ext _ _ _ (by omega : 6 < 8),
    halfword_ext _ _ _ (by omega : 7 < 8)]
  rfl

theorem padding_start_spec :
    arm_vectors.padding_start ⦃ halves => halfBytes halves = 0x80 :: List.replicate 15 0 ⦄ := by
  unfold arm_vectors.padding_start arm_vectors.PADDING_START
  simp only [lift, bind_ok, core.core_arch.arm_shared.neon.generated.vcreate_u64,
    core.core_arch.arm_shared.neon.generated.vcombine_u64, core.core_arch.arm_shared.neon.generated.vreinterpretq_u16_u64,
    WP.spec_ok]
  decide +kernel

/-- A half of a register whose upper part is `upper`. -/
theorem halfword_of_upper (upper : Arm.HalfRegister) (place : Nat) (inside : place < 4) :
    Arm.halfword (Arm.insUpperHalf 0 upper) (4 + place) = upper.extractLsb' (16 * place) 16 := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit small
  simp only [Arm.halfword, Arm.insUpperHalf, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp [small, show ¬ 16 * (4 + place) + bit < 64 by omega, show 16 * (4 + place) + bit - 64 = 16 * place + bit by omega]

theorem three_halves (word nextWord : Word) :
    let halves : Arm.HalfRegister := (word >>> 16).setWidth 64 <<< 16 ||| (word &&& 65535#32).setWidth 64 <<< 32
      ||| (nextWord >>> 16).setWidth 64 <<< 48
    halves.extractLsb' 16 16 = (word >>> 16).setWidth 16 ∧ halves.extractLsb' 32 16 = word.setWidth 16 ∧
      halves.extractLsb' 48 16 = (nextWord >>> 16).setWidth 16 := by
  have mask (bit : Nat) : (65535#32).getLsbD bit = decide (bit < 16) := by
    rw [show 65535#32 = BitVec.ofNat 32 (2 ^ 16 - 1) from rfl, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
    by_cases low : bit < 16
    · simp [low, show bit < 32 by omega]
    · simp [low]
  refine ⟨?_, ?_, ?_⟩ <;> apply BitVec.eq_of_getLsbD_eq <;> intro bit small <;>
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and, mask]
  · simp [small, show bit < 64 by omega, show 16 + bit < 64 by omega, show 16 + bit < 32 by omega, show 16 + bit < 48 by omega]
  · simp [small, show bit < 64 by omega, show 32 + bit < 64 by omega, show 32 + bit < 48 by omega, show 32 + bit - 16 = 16 + bit by omega,
      BitVec.getLsbD_of_ge word (16 + (16 + bit)) (by omega)]
  · simp [small, show bit < 64 by omega, show 48 + bit < 64 by omega, show 48 + bit - 16 = 32 + bit by omega, show 48 + bit - 32 = 16 + bit by omega,
      BitVec.getLsbD_of_ge word (16 + (32 + bit)) (by omega)]

/-- The last six bytes: a word, then the high half of the next one. -/
theorem last_three_halves_spec (word nextWord : Std.U32) :
    arm_vectors.last_three_halves word nextWord ⦃ halves =>
      (halfBytes halves).drop 10 = bigEndian 4 word.val ++ bigEndian 2 (nextWord.val / 2 ^ 16) ⦄ := by
  have right (value : Std.U32) : value >>> 16#i32 = ok ⟨value.bv >>> 16⟩ := rfl
  have left16 (value : Std.U64) : value <<< 16#i32 = ok ⟨value.bv <<< 16⟩ := rfl
  have left32 (value : Std.U64) : value <<< 32#i32 = ok ⟨value.bv <<< 32⟩ := rfl
  have left48 (value : Std.U64) : value <<< 48#i32 = ok ⟨value.bv <<< 48⟩ := rfl
  unfold arm_vectors.last_three_halves
  simp only [lift, bind_ok, right, left16, left32, left48, core.core_arch.arm_shared.neon.generated.vcreate_u64,
    core.core_arch.arm_shared.neon.generated.vcombine_u64, core.core_arch.arm_shared.neon.generated.vreinterpretq_u16_u64,
    WP.spec_ok]
  obtain ⟨five, six, seven⟩ := three_halves word.bv nextWord.bv
  have word_small : word.val < 2 ^ 32 := word.bv.isLt
  have next_small : nextWord.val < 2 ^ 32 := nextWord.bv.isLt
  have whole := bigEndian_halves (word.val / 2 ^ 16) (word.val % 2 ^ 16) (by omega) (by omega)
  rw [show word.val / 2 ^ 16 * 2 ^ 16 + word.val % 2 ^ 16 = word.val by omega] at whole
  have cut (register : Arm.Register) : (halfBytes register).drop 10 = bigEndian 2 (Arm.halfword register (4 + 1)).toNat
      ++ (bigEndian 2 (Arm.halfword register (4 + 2)).toNat ++ bigEndian 2 (Arm.halfword register (4 + 3)).toNat) := rfl
  rw [whole, List.append_assoc]
  refine (cut _).trans ?_
  refine congrArg₂ _ ?_ (congrArg₂ _ ?_ ?_)
  · refine (congrArg (fun half : BitVec 16 => bigEndian 2 half.toNat)
      ((halfword_of_upper _ 1 (by omega)).trans five)).trans ?_
    congr 1
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (by change word.val / _ < _; omega)
  · refine (congrArg (fun half : BitVec 16 => bigEndian 2 half.toNat)
      ((halfword_of_upper _ 2 (by omega)).trans six)).trans ?_
    congr 1
  · refine (congrArg (fun half : BitVec 16 => bigEndian 2 half.toNat)
      ((halfword_of_upper _ 3 (by omega)).trans seven)).trans ?_
    congr 1
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (by change nextWord.val / _ < _; omega)

/-! ## The pieces of a block -/

/-- The first sixteen bytes of an address. -/
theorem first_words_spec (hashAddress : address.Address) :
    arm_hashes.first_words hashAddress ⦃ words => registerBytes words = (addressValues hashAddress).take 16 ⦄ := by
  have bytes_are : (Array.to_slice hashAddress.bytes).val = hashAddress.bytes.val := by simp [Array.to_slice]
  have first_is := List.getElem?_eq_getElem (l := (wholeChunks 16#usize (Array.to_slice hashAddress.bytes)).val)
    (i := (0#usize).val) (by rw [wholeChunks_length, bytes_are]; simp)
  unfold arm_hashes.first_words address.Address.as_bytes arm_vectors.whole_chunks
  simp only [lift, bind_ok, as_chunks_is 16#usize (Array.to_slice hashAddress.bytes) (by simp), uncurry_apply_pair,
    slice_read _ _ _ first_is]
  apply WP.spec_mono (load_value_spec _)
  intro words words_are
  rw [words_are, wholeChunks_get _ _ _ _ first_is, bytes_are]
  simp [addressValues, byteValues, List.map_take]

/-- The last six bytes of an address. -/
theorem end_of_address_spec (hashAddress : address.Address) :
    arm_hashes.end_of_address hashAddress ⦃ halves =>
      (halfBytes halves).drop 10 = (addressValues hashAddress).drop 16 ⦄ := by
  obtain ⟨bytes⟩ := hashAddress
  have length : bytes.val.length = 22 := by simp
  have read (place : Std.Usize) (inside : place.val < 22) := array_read bytes place _
    (List.getElem?_eq_getElem (by rw [length]; exact inside))
  unfold arm_hashes.end_of_address address.Address.as_bytes
  simp only [bind_ok, read 16#usize (by simp), read 17#usize (by simp), read 18#usize (by simp), read 19#usize (by simp),
    read 20#usize (by simp), read 21#usize (by simp), lift]
  apply WP.spec_mono (last_three_halves_spec _ _)
  intro halves halves_are
  have number (b0 b1 b2 b3 : Std.U8) : (core.num.U32.from_be_bytes (Array.make 4#usize [b0, b1, b2, b3])).val
      = b0.val * 2 ^ 24 + b1.val * 2 ^ 16 + b2.val * 2 ^ 8 + b3.val := by
    have is_word := congrArg BitVec.toNat (word_of_four_bytes b0 b1 b2 b3)
    refine Eq.trans ?_ (is_word.trans ?_)
    · rfl
    · have s0 : b0.val < 256 := b0.bv.isLt
      have s1 : b1.val < 256 := b1.bv.isLt
      have s2 : b2.val < 256 := b2.bv.isLt
      have s3 : b3.val < 256 := b3.bv.isLt
      simp only [wordOfBytes, List.foldl_cons, List.foldl_nil, BitVec.toNat_ofNat]
      omega
  have small (byte : Std.U8) : byte.val < 256 := byte.bv.isLt
  rw [halves_are, number, number, bigEndian_of_bytes _ _ _ _ (small _) (small _) (small _) (small _), bigEndian_two]
  have tail_is : bytes.val.drop 16 = [bytes.val[16], bytes.val[17], bytes.val[18], bytes.val[19], bytes.val[20],
      bytes.val[21]] := by
    apply List.ext_getElem
    · simp
    · intro place one two
      simp only [List.length_cons, List.length_nil] at two
      rcases (by omega : place = 0 ∨ place = 1 ∨ place = 2 ∨ place = 3 ∨ place = 4 ∨ place = 5)
        with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  rw [addressValues, byteValues, ← List.map_drop, tail_is]
  have s4 := small bytes.val[20]
  have s5 := small bytes.val[21]
  have zero : (0#u8).val = 0 := by simp
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.cons.injEq, and_true, zero]
  have same20 : (bytes.val[(20#usize).val]) = bytes.val[20] := rfl
  have same21 : (bytes.val[(21#usize).val]) = bytes.val[21] := rfl
  rw [same20, same21]
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩ <;> omega

/-- The last words of a block: the length, in bits, of the message before the padding. -/
theorem length_words_spec (tailBytes : Std.Usize) (few : tailBytes.val < 2 ^ 20) :
    arm_hashes.length_words tailBytes ⦃ words =>
      Arm.words words = [0, 0, 0, BitVec.ofNat 32 (8 * (64 + tailBytes.val))] ⦄ := by
  have block_size : params.SHA256_BLOCK_SIZE_BYTES.val = 64 := by simp [params.SHA256_BLOCK_SIZE_BYTES]
  have eight : arm_hashes.BITS_PER_BYTE.val = 8 := by simp [arm_hashes.BITS_PER_BYTE]
  unfold arm_hashes.length_words
  apply WP.spec_bind (Pₘ := fun length : Std.U32 => length.val = 8 * (64 + tailBytes.val))
  · unfold arm_hashes.length_in_bits
    step as ⟨ total, total_is ⟩
    step as ⟨ bits, bits_is ⟩
    rw [UScalar.cast_val_eq, bits_is, total_is, block_size, eight]
    simp only [UScalarTy.U32_numBits_eq]
    omega
  · intro length length_is
    apply WP.spec_mono (ArmRounds.load_words_spec _)
    intro words words_are
    rw [words_are, wordsOf, Array.make_val]
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    refine ⟨rfl, rfl, rfl, ?_⟩
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, ← length_is]
    exact (Nat.mod_eq_of_lt length.bv.isLt).symm

end ShrincsProofs.Rust.ArmMessages
