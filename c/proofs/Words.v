(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* Facts about the 32-bit words of VST that the proofs of src/indexes.h share: shifts, masks, an
   appended byte, and the narrowing of a small value. *)

Require Import VST.floyd.proofauto.
Local Open Scope Z_scope.

(* ---- Words and numbers ---- *)

Lemma two_power_positive : forall exponent, 0 <= exponent -> 0 < 2 ^ exponent.
Proof. intros. apply Z.pow_pos_nonneg; lia. Qed.

(* The mask of the low `width` bits. *)
Lemma low_mask_word : forall width, 0 <= width < 32 ->
  Int.sub (Int.shl (Int.repr 1) (Int.repr width)) (Int.repr 1) = Int.repr (2 ^ width - 1).
Proof.
  intros width width_fits.
  rewrite Int.shl_mul_two_p, two_p_correct, Int.unsigned_repr by (rep_lia || lia).
  rewrite mul_repr, sub_repr. f_equal. lia.
Qed.

(* A left shift by a byte, then the next byte in the free low bits: the number grows by a byte. *)
Lemma append_byte_word : forall held byte, 0 <= held < 2 ^ 24 -> 0 <= byte < 256 ->
  Int.or (Int.shl (Int.repr held) (Int.repr 8)) (Int.repr byte) = Int.repr (held * 256 + byte).
Proof.
  intros held byte held_fits byte_fits.
  rewrite Int.shl_mul_two_p, two_p_correct, (Int.unsigned_repr 8) by rep_lia.
  rewrite mul_repr, or_repr. f_equal.
  change (2 ^ 8) with 256.
  assert (disjoint : Z.land (held * 256) byte = 0).
  { replace byte with (Z.land (Z.ones 8) byte) at 1
      by (rewrite Z.land_comm, Z.land_ones by lia; apply Z.mod_small; change (2 ^ 8) with 256; lia).
    rewrite Z.land_assoc, Z.land_ones by lia. change (2 ^ 8) with 256.
    rewrite Z_mod_mult. apply Z.land_0_l. }
  rewrite <- Z.lxor_lor by exact disjoint.
  rewrite <- Z.add_nocarry_lxor by exact disjoint. reflexivity.
Qed.

Lemma shift_right_word : forall held shift, 0 <= held <= Int.max_unsigned -> 0 <= shift < 32 ->
  Int.shru (Int.repr held) (Int.repr shift) = Int.repr (held / 2 ^ shift).
Proof.
  intros held shift held_fits shift_fits.
  rewrite Int.shru_div_two_p, two_p_correct, !Int.unsigned_repr by rep_lia. reflexivity.
Qed.

Lemma and_mask_word : forall held width, 0 <= width ->
  Int.and (Int.repr held) (Int.repr (2 ^ width - 1)) = Int.repr (held mod 2 ^ width).
Proof.
  intros held width width_nonnegative.
  rewrite and_repr. f_equal.
  replace (2 ^ width - 1) with (Z.ones width) by (rewrite Z.ones_equiv; lia).
  apply Z.land_ones. lia.
Qed.

(* A value below 2 ^ 16 is its own 16-bit word. *)
Lemma zero_extend_small : forall value, 0 <= value < 2 ^ 16 ->
  Int.zero_ext 16 (Int.repr value) = Int.repr value.
Proof.
  intros value value_fits.
  rewrite Int.zero_ext_and, two_p_correct, and_mask_word, Z.mod_small by lia. reflexivity.
Qed.

(* A value below 2 ^ 8 is its own byte. *)
Lemma zero_extend_byte : forall value, 0 <= value < 2 ^ 8 ->
  Int.zero_ext 8 (Int.repr value) = Int.repr value.
Proof.
  intros value value_fits.
  rewrite Int.zero_ext_and by lia. rewrite two_p_correct, and_repr.
  replace (2 ^ 8 - 1) with (Z.ones 8) by reflexivity.
  rewrite Z.land_ones, Z.mod_small by lia. reflexivity.
Qed.

