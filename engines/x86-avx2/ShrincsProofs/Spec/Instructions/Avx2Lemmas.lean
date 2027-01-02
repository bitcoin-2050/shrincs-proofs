/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

The doublewords that the instructions of `Avx2.lean` leave in a register, place by place.
-/
import ShrincsProofs.Spec.Instructions.Avx2

namespace ShrincsProofs.Spec.Instructions.Avx2

open ShrincsProofs.Spec.Sha256 (Word)

/-- A place among eight is one of the eight. -/
theorem eight_places {motive : Nat → Prop} (at0 : motive 0) (at1 : motive 1) (at2 : motive 2) (at3 : motive 3)
    (at4 : motive 4) (at5 : motive 5) (at6 : motive 6) (at7 : motive 7) : ∀ place, place < 8 → motive place
  | 0, _ => at0 | 1, _ => at1 | 2, _ => at2 | 3, _ => at3 | 4, _ => at4 | 5, _ => at5 | 6, _ => at6 | 7, _ => at7

theorem above_the_lowest {width : Nat} (high : BitVec width) (low : Word) (start : Nat) :
    (high ++ low).extractLsb' (start + 32) 32 = high.extractLsb' start 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit small
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', BitVec.getLsbD_append,
    ite_eq_right (by omega), show start + 32 + bit - 32 = start + bit by omega]

theorem the_lowest {width : Nat} (high : BitVec width) (low : Word) : (high ++ low).extractLsb' 0 32 = low := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit small
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, ite_eq_left (by omega)]
  simp [small]

theorem dword_ofDwords (at_ : Nat → Word) : ∀ place, place < 8 → dword (ofDwords at_) place = at_ place := by
  unfold dword ofDwords
  apply eight_places
  · exact the_lowest _ _
  · exact (above_the_lowest _ _ 0).trans (the_lowest _ _)
  · exact (above_the_lowest _ _ 32).trans ((above_the_lowest _ _ 0).trans (the_lowest _ _))
  · exact (above_the_lowest _ _ 64).trans
      ((above_the_lowest _ _ 32).trans ((above_the_lowest _ _ 0).trans (the_lowest _ _)))
  · exact (above_the_lowest _ _ 96).trans ((above_the_lowest _ _ 64).trans
      ((above_the_lowest _ _ 32).trans ((above_the_lowest _ _ 0).trans (the_lowest _ _))))
  · exact (above_the_lowest _ _ 128).trans ((above_the_lowest _ _ 96).trans ((above_the_lowest _ _ 64).trans
      ((above_the_lowest _ _ 32).trans ((above_the_lowest _ _ 0).trans (the_lowest _ _)))))
  · exact (above_the_lowest _ _ 160).trans ((above_the_lowest _ _ 128).trans
      ((above_the_lowest _ _ 96).trans ((above_the_lowest _ _ 64).trans
        ((above_the_lowest _ _ 32).trans ((above_the_lowest _ _ 0).trans (the_lowest _ _))))))
  · exact (above_the_lowest _ _ 192).trans ((above_the_lowest _ _ 160).trans
      ((above_the_lowest _ _ 128).trans ((above_the_lowest _ _ 96).trans ((above_the_lowest _ _ 64).trans
        ((above_the_lowest _ _ 32).trans ((above_the_lowest _ _ 0).trans (by simp)))))))

/-! ## Place by place -/

theorem dword_pand (first second : Register) (place : Nat) :
    dword (pand first second) place = dword first place &&& dword second place := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit small
  simp [dword, pand, small]

theorem dword_pandn (first second : Register) (place : Nat) (inside : place < 8) :
    dword (pandn first second) place = ~~~dword first place &&& dword second place := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit small
  simp [dword, pandn, small, show 32 * place + bit < 256 by omega]

theorem dword_por (first second : Register) (place : Nat) :
    dword (por first second) place = dword first place ||| dword second place := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit small
  simp [dword, por, small]

theorem dword_pxor (first second : Register) (place : Nat) :
    dword (pxor first second) place = dword first place ^^^ dword second place := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit small
  simp [dword, pxor, small]

theorem dword_pslld (source : Register) (count : BitVec 8) (low : count.toNat ≤ 31) (place : Nat) (inside : place < 8) :
    dword (pslld source count) place = dword source place <<< count.toNat := by
  rw [pslld, ite_eq_right (by omega), dword_ofDwords _ place inside]

theorem dword_psrld (source : Register) (count : BitVec 8) (low : count.toNat ≤ 31) (place : Nat) (inside : place < 8) :
    dword (psrld source count) place = dword source place >>> count.toNat := by
  rw [psrld, ite_eq_right (by omega), dword_ofDwords _ place inside]

/-! ## Bytes of a doubleword -/

/-- The doubleword that four bytes of a register make. -/
def fourBytes (at_ : Nat → BitVec 8) (place : Nat) : Word :=
  (at_ (4 * place + 3) ++ at_ (4 * place + 2)) ++ (at_ (4 * place + 1) ++ at_ (4 * place))

theorem dword_ofBytes (at_ : Nat → BitVec 8) (place : Nat) (inside : place < 8) :
    dword (ofBytes at_) place = fourBytes at_ place := by
  rw [ofBytes, ofWords, dword_ofDwords _ place inside, fourBytes, show 2 * (2 * place + 1) + 1 = 4 * place + 3 by omega,
    show 2 * (2 * place + 1) = 4 * place + 2 by omega, show 2 * (2 * place) + 1 = 4 * place + 1 by omega,
    show 2 * (2 * place) = 4 * place by omega]

/-- A bit of four bytes is a bit of one of them. -/
theorem bit_of_fourBytes (at_ : Nat → BitVec 8) (place bit : Nat) (small : bit < 32) :
    (fourBytes at_ place).getLsbD bit = (at_ (4 * place + bit / 8)).getLsbD (bit % 8) := by
  simp only [fourBytes, BitVec.getLsbD_append]
  rcases (by omega : bit < 8 ∨ (8 ≤ bit ∧ bit < 16) ∨ (16 ≤ bit ∧ bit < 24) ∨ 24 ≤ bit) with low | low | low | low
  · rw [ite_eq_left (by omega), ite_eq_left low, show bit / 8 = 0 by omega, show bit % 8 = bit by omega, Nat.add_zero]
  · rw [ite_eq_left (by omega), ite_eq_right (by omega), show bit / 8 = 1 by omega, show bit % 8 = bit - 8 by omega]
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), show bit / 8 = 2 by omega, show bit % 8 = bit - 16 by omega,
      show bit - (8 + 8) = bit - 16 by omega]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), show bit / 8 = 3 by omega, show bit % 8 = bit - 24 by omega,
      show bit - (8 + 8) - 8 = bit - 24 by omega]

theorem bit_of_byte (register : Register) (place more bit : Nat) (inside : more < 4) (small : bit < 8) :
    (byte register (4 * place + more)).getLsbD bit = (dword register place).getLsbD (8 * more + bit) := by
  simp only [byte, dword, BitVec.getLsbD_extractLsb', small, show 8 * more + bit < 32 by
    omega, decide_true, Bool.true_and]
  congr 1
  omega

theorem dword_of_its_bytes (register : Register) (place : Nat) : fourBytes (byte register) place
    = dword register place := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit small
  rw [bit_of_fourBytes _ _ _ small, bit_of_byte _ _ _ _ (by omega) (by omega), Nat.div_add_mod]

/-- Where the mask holds only ones, or only zeros, a whole doubleword is chosen. -/
theorem dword_pblendvb (ifZero ifOne mask : Register) (place : Nat) (inside : place < 8) (chosen : Bool)
    (whole : dword mask place = if chosen then 0xffffffff else 0) :
    dword (pblendvb ifZero ifOne mask) place = if chosen then dword ifOne place else dword ifZero place := by
  have sign (more : Nat) (small : more < 4) : (byte mask (4 * place + more)).getLsbD 7 = chosen := by
    rw [bit_of_byte _ _ _ _ small (by omega), whole]
    rcases (by omega : more = 0 ∨ more = 1 ∨ more = 2 ∨ more = 3) with rfl | rfl | rfl | rfl <;> cases chosen <;> decide
  rw [pblendvb, dword_ofBytes _ _ inside]
  apply BitVec.eq_of_getLsbD_eq
  intro bit small
  rw [bit_of_fourBytes _ _ _ small, sign _ (by omega)]
  cases chosen
  · simp only [Bool.false_eq_true, ite_false]
    rw [bit_of_byte _ _ _ _ (by omega) (by omega), Nat.div_add_mod]
  · simp only [ite_true]
    rw [bit_of_byte _ _ _ _ (by omega) (by omega), Nat.div_add_mod]

theorem dword_pcmpgtd (first second : Register) (place : Nat) (inside : place < 8) :
    dword (pcmpgtd first second) place
      = if (dword second place).slt (dword first place) then 0xffffffff else 0 := dword_ofDwords _ place inside

/-- The lowest bit of a doubleword in every place. -/
theorem dword_low_bit_everywhere (register : Register) (place : Nat) (inside : place < 8) :
    dword (psrad (pslld register 31) 31) place
      = if (dword register place).getLsbD 0 then 0xffffffff else 0 := by
  rw [psrad]
  refine (dword_ofDwords _ place inside).trans ?_
  rw [dword_pslld _ _ (by decide) _ inside]
  generalize dword register place = value
  apply BitVec.eq_of_getLsbD_eq
  intro bit small
  have top : (value <<< 31).msb = value.getLsbD 0 := by simp [BitVec.msb_eq_getLsbD_last]
  change ((value <<< 31).sshiftRight 31).getLsbD bit = _
  rw [BitVec.getLsbD_sshiftRight, top]
  have ones : (0xffffffff : BitVec 32).getLsbD bit = true := by
    rw [show (0xffffffff : BitVec 32) = BitVec.allOnes 32 by decide, BitVec.getLsbD_allOnes]; simpa using small
  have shifted : (value <<< 31).getLsbD (31 + bit) = (decide (bit = 0) && value.getLsbD 0) := by
    by_cases first : bit = 0
    · subst first; simp
    · simp [first, show ¬ 31 + bit < 32 by omega]
  rw [shifted]
  cases value.getLsbD 0 <;> simp only [Bool.false_eq_true, ite_true, ite_false, ones] <;>
    simp [small, show ¬ 32 ≤ bit by omega]
  omega

/-! ## Quadwords -/

theorem dword_of_qword (register : Register) (place : Nat) :
    dword register place = (qword register (place / 2)).extractLsb' (32 * (place % 2)) 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit small
  simp only [dword, qword, BitVec.getLsbD_extractLsb', small, show 32 * (place % 2) + bit < 64 by omega, decide_true,
    Bool.true_and]
  congr 1
  omega

theorem qword_ofQwords (at_ : Nat → BitVec 64) (place : Nat) (inside : place < 4) :
    qword (ofQwords at_) place = at_ place := by
  apply BitVec.eq_of_toNat_eq
  rw [qword, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have joined {high low : Nat} (first : BitVec high) (second : BitVec low) :
      (first ++ second).toNat = first.toNat * 2 ^ low + second.toNat := by
    rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt second.isLt, Nat.shiftLeft_eq]
  simp only [ofQwords, joined]
  have small0 := (at_ 0).isLt
  have small1 := (at_ 1).isLt
  have small2 := (at_ 2).isLt
  have small3 := (at_ 3).isLt
  rcases (by omega : place = 0 ∨ place = 1 ∨ place = 2 ∨ place = 3) with rfl | rfl | rfl | rfl <;> omega

/-- Two registers with the same eight doublewords are the same. -/
theorem register_ext (first second : Register) (same : ∀ place, place < 8 → dword first place = dword second place) :
    first = second := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit small
  have here := congrArg (fun word => word.getLsbD (bit % 32)) (same (bit / 32) (by omega))
  simpa [dword, Nat.mod_lt, Nat.div_add_mod] using here

end ShrincsProofs.Spec.Instructions.Avx2
