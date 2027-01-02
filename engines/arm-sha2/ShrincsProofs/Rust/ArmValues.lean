/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

The values of 16 bytes that the crate keeps in registers of 64-bit Arm processors (`src/arm_vectors.rs`), as Aeneas
translated it: the bytes of a register are those of its four words, each with its first byte the most significant.
-/
import ShrincsProofs.Rust.ArmRounds
import ShrincsProofs.Rust.Bytes

open Aeneas Aeneas.Std Result
open ShrincsProofs.Spec ShrincsProofs.Spec.Sha256 ShrincsProofs.Spec.Instructions
open ShrincsProofs.Rust.Sha256 ShrincsProofs.Rust.Chunks ShrincsProofs.Rust.Copies ShrincsProofs.Rust.Loops
open ShrincsProofs.Rust.ArmLanes ShrincsProofs.Rust.ArmRounds ShrincsProofs.Rust.Bytes

namespace ShrincsProofs.Rust.ArmValues

open bitcoin2050_shrincs

/-- The 16 bytes that a register holds. -/
def registerBytes (register : Arm.Register) : List Nat := wordBytes (Arm.words register)

/-! ## Registers as numbers -/

theorem word_value (register : Arm.Register) (place : Nat) :
    (Arm.word register place).toNat = register.toNat / 2 ^ (32 * place) % 2 ^ 32 := by
  rw [Arm.word, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

theorem byte_value (register : Arm.Register) (place : Nat) :
    (Arm.byte register place).toNat = register.toNat / 2 ^ (8 * place) % 2 ^ 8 := by
  rw [Arm.byte, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

theorem halfword_value (register : Arm.Register) (place : Nat) :
    (Arm.halfword register place).toNat = register.toNat / 2 ^ (16 * place) % 2 ^ 16 := by
  rw [Arm.halfword, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

theorem doubleword_value (register : Arm.Register) (place : Nat) :
    (Arm.doubleword register place).toNat = register.toNat / 2 ^ (64 * place) % 2 ^ 64 := by
  rw [Arm.doubleword, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

/-- The word of `REV32`: its four bytes, the other way round. -/
theorem reversed_word_value (register : Arm.Register) (place : Nat) (inside : place < 4) :
    (Arm.word (Arm.rev32Bytes register) place).toNat
      = (Arm.byte register (4 * place)).toNat * 2 ^ 24 + (Arm.byte register (4 * place + 1)).toNat * 2 ^ 16
        + (Arm.byte register (4 * place + 2)).toNat * 2 ^ 8 + (Arm.byte register (4 * place + 3)).toNat := by
  rw [Arm.rev32Bytes, Arm.word_ofWords _ _ inside, append_value, append_value, append_value]
  omega

/-- Four registers that hold a block hold its sixteen words. -/
theorem words_of_registers (registers : List Arm.Register) (four : registers.length = 4) :
    blockWords (registers.flatMap registerBytes) = registers.flatMap Arm.words := by
  match registers, four with
  | [r0, r1, r2, r3], _ =>
    simp only [registerBytes, wordBytes, Arm.words, List.flatMap_cons, List.flatMap_nil, List.append_nil, blockWords]
    have step (word : Word) (rest : List Nat) (count : Nat) :
        (pieces 4 (bigEndian 4 word.toNat ++ rest) (count + 1)).map wordOfBytes
          = word :: (pieces 4 rest count).map wordOfBytes := by
      rw [pieces, List.take_left' (bigEndian_length 4 _), List.drop_left' (bigEndian_length 4 _), List.map_cons,
        words_of_bytes]
    have last (word : Word) : (pieces 4 (bigEndian 4 word.toNat) 1).map wordOfBytes = [word] := by
      have := step word [] 0
      simpa [pieces] using this
    simp only [List.append_assoc, step, last, List.cons_append, List.nil_append]

/-! ## Loading and storing a value -/

/-- The bytes of a register whose words are turned round: those of the register, from the lowest. -/
theorem registerBytes_reversed (register : Arm.Register) :
    registerBytes (Arm.rev32Bytes register) = (List.range 16).map fun place => (Arm.byte register place).toNat := by
  have small (place : Nat) : (Arm.byte register place).toNat < 256 := (Arm.byte register place).isLt
  have turned (place : Nat) (inside : place < 4) :
      bigEndian 4 (Arm.word (Arm.rev32Bytes register) place).toNat = [(Arm.byte register (4 * place)).toNat,
        (Arm.byte register (4 * place + 1)).toNat, (Arm.byte register (4 * place + 2)).toNat,
        (Arm.byte register (4 * place + 3)).toNat] := by
    rw [reversed_word_value _ _ inside]
    exact bigEndian_of_bytes _ _ _ _ (small _) (small _) (small _) (small _)
  simp only [registerBytes, wordBytes, Arm.words, List.flatMap_cons, List.flatMap_nil, turned 0 (by omega),
    turned 1 (by omega), turned 2 (by omega), turned 3 (by omega)]
  rfl

/-- A register in one piece, from its two halves. -/
theorem whole_of_halves (value : BitVec 128) :
    Arm.insUpperHalf (value.setWidth 64) ((value >>> 64).setWidth 64) = value := by
  apply BitVec.eq_of_toNat_eq
  have small := value.isLt
  rw [Arm.insUpperHalf, append_value, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow]
  omega

/-- The byte `place` of a value is the byte `place` of the register, from the lowest. -/
theorem byte_of_sixteen (value : Array Std.U8 16#usize) :
    ((List.range 16).map fun place => (Arm.byte (core.num.U128.from_le_bytes value).bv place).toNat)
      = byteValues value.val := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, rfl⟩ := sixteen_values value
  have number := sixteen_bytes_value b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
  change (core.num.U128.from_le_bytes _).bv.toNat = _ at number
  have small (byte : Std.U8) : byte.val < 256 := byte.bv.isLt
  have s0 := small b0
  have s1 := small b1
  have s2 := small b2
  have s3 := small b3
  have s4 := small b4
  have s5 := small b5
  have s6 := small b6
  have s7 := small b7
  have s8 := small b8
  have s9 := small b9
  have s10 := small b10
  have s11 := small b11
  have s12 := small b12
  have s13 := small b13
  have s14 := small b14
  have s15 := small b15
  simp only [List.range, List.range.loop, List.map_cons, List.map_nil, byte_value, number, byteValues, Array.make_val,
    List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem load_value_spec (value : Array Std.U8 16#usize) :
    arm_vectors.load_value value ⦃ register => registerBytes register = byteValues value.val ⦄ := by
  have shifted (bytes : Std.U128) : bytes >>> 64#i32 = ok ⟨bytes.bv >>> 64⟩ := rfl
  unfold arm_vectors.load_value
  simp only [lift, bind_ok, shifted, core.core_arch.arm_shared.neon.generated.vcreate_u64,
    core.core_arch.arm_shared.neon.generated.vcombine_u64, core.core_arch.arm_shared.neon.generated.vreinterpretq_u8_u64,
    core.core_arch.arm_shared.neon.generated.vrev32q_u8, core.core_arch.arm_shared.neon.generated.vreinterpretq_u32_u8,
    WP.spec_ok]
  refine (congrArg (fun register => registerBytes (Arm.rev32Bytes register)) (whole_of_halves _)).trans ?_
  rw [registerBytes_reversed, byte_of_sixteen]

/-- The bytes of a register, from those of its words. -/
theorem byte_of_word (register : Arm.Register) (place more : Nat) (inside : more < 4) :
    (Arm.byte register (4 * place + more)).toNat = (Arm.word register place).toNat / 2 ^ (8 * more) % 256 := by
  rw [byte_value, word_value, show 8 * (4 * place + more) = 32 * place + 8 * more by omega, Nat.pow_add,
    ← Nat.div_div_eq_div_mul]
  generalize register.toNat / 2 ^ (32 * place) = value
  rcases (by omega : more = 0 ∨ more = 1 ∨ more = 2 ∨ more = 3) with rfl | rfl | rfl | rfl <;> omega

/-- Four bytes that make a number. -/
theorem four_bytes_of (value : Nat) (small : value < 2 ^ 32) : ∃ b0 b1 b2 b3, b0 < 256 ∧ b1 < 256 ∧ b2 < 256 ∧ b3 < 256 ∧
    value = b3 * 2 ^ 24 + b2 * 2 ^ 16 + b1 * 2 ^ 8 + b0 :=
  ⟨value % 256, value / 2 ^ 8 % 256, value / 2 ^ 16 % 256, value / 2 ^ 24, by omega⟩

/-- Turned round twice, the words are as they were. -/
theorem reversed_twice (register : Arm.Register) : Arm.rev32Bytes (Arm.rev32Bytes register) = register := by
  apply Arm.register_ext
  have same (place : Nat) (inside : place < 4) :
      Arm.word (Arm.rev32Bytes (Arm.rev32Bytes register)) place = Arm.word register place := by
    apply BitVec.eq_of_toNat_eq
    have digits (b0 b1 b2 b3 : Nat) (s0 : b0 < 256) (s1 : b1 < 256) (s2 : b2 < 256) (s3 : b3 < 256) :
        (b3 * 2 ^ 24 + b2 * 2 ^ 16 + b1 * 2 ^ 8 + b0) / 2 ^ (8 * 0) % 256 = b0 ∧
        (b3 * 2 ^ 24 + b2 * 2 ^ 16 + b1 * 2 ^ 8 + b0) / 2 ^ (8 * 1) % 256 = b1 ∧
        (b3 * 2 ^ 24 + b2 * 2 ^ 16 + b1 * 2 ^ 8 + b0) / 2 ^ (8 * 2) % 256 = b2 ∧
        (b3 * 2 ^ 24 + b2 * 2 ^ 16 + b1 * 2 ^ 8 + b0) / 2 ^ (8 * 3) % 256 = b3 := by omega
    obtain ⟨b0, b1, b2, b3, s0, s1, s2, s3, word_is⟩ := four_bytes_of _ (Arm.word register place).isLt
    obtain ⟨d0, d1, d2, d3⟩ := digits b0 b1 b2 b3 s0 s1 s2 s3
    obtain ⟨t0, t1, t2, t3⟩ := digits b3 b2 b1 b0 s3 s2 s1 s0
    have first (other : Arm.Register) := byte_of_word other place 0 (by omega)
    simp only [Nat.add_zero] at first
    simp only [reversed_word_value _ _ inside, first, byte_of_word _ _ _ (by omega : 1 < 4),
      byte_of_word _ _ _ (by omega : 2 < 4), byte_of_word _ _ _ (by omega : 3 < 4), word_is, d0, d1, d2, d3, t0, t1,
      t2, t3]
  simp only [Arm.words, same 0 (by omega), same 1 (by omega), same 2 (by omega), same 3 (by omega)]

theorem store_value_spec (register : Arm.Register) :
    arm_vectors.store_value register ⦃ value => byteValues value.val = registerBytes register ⦄ := by
  have shifted (half : Std.U128) : half <<< 64#i32 = ok ⟨half.bv <<< 64⟩ := rfl
  unfold arm_vectors.store_value
  simp only [lift, bind_ok, shifted, core.core_arch.arm_shared.neon.generated.vreinterpretq_u8_u32,
    core.core_arch.arm_shared.neon.generated.vrev32q_u8, core.core_arch.arm_shared.neon.generated.vreinterpretq_u64_u8,
    core.core_arch.arm_shared.neon.generated.vgetq_lane_u64, WP.spec_ok]
  have whole : (Arm.umovDoubleword (Arm.rev32Bytes register) 0).setWidth 128
      ||| (Arm.umovDoubleword (Arm.rev32Bytes register) 1).setWidth 128 <<< 64 = Arm.rev32Bytes register := by
    generalize Arm.rev32Bytes register = turned
    have small := turned.isLt
    have halves := append_value (Arm.umovDoubleword turned 1) (Arm.umovDoubleword turned 0)
    have joined : (Arm.umovDoubleword turned 0).setWidth 128 ||| (Arm.umovDoubleword turned 1).setWidth 128 <<< 64
        = Arm.umovDoubleword turned 1 ++ Arm.umovDoubleword turned 0 := by
      apply BitVec.eq_of_getLsbD_eq
      intro bit inside
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_append]
      by_cases lower : bit < 64
      · simp [lower, inside]
      · simp [lower, inside, show bit - 64 < 128 by omega, BitVec.getLsbD_of_ge (Arm.umovDoubleword turned 0) bit (by omega)]
    rw [joined]
    apply BitVec.eq_of_toNat_eq
    rw [halves, Arm.umovDoubleword, Arm.umovDoubleword, doubleword_value, doubleword_value]
    omega
  have bytes := registerBytes_reversed (Arm.rev32Bytes register)
  rw [reversed_twice] at bytes
  rw [bytes]
  simp only [core.num.U128.to_le_bytes, Array.from_val, byteValues, List.map_map]
  refine (congrArg (fun value : BitVec 128 => value.toLEBytes.map BitVec.toNat) whole).trans ?_
  rw [bytes_of_128_bits]
  simp only [byte_value]

end ShrincsProofs.Rust.ArmValues
