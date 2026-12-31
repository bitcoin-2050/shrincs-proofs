(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* Numbers written byte by byte, the most significant first: what the shifts and the conversions of the C store
   is what the specification writes. *)

Require Import VST.floyd.proofauto.
From ShrincsProofsC Require Import Bytes SpecificationSha256 ProgramStream.
Local Open Scope Z_scope.

(* Byte `position` of a number, counted from the least significant. *)
Definition byte_of_number (value position : Z) : byte := Byte.repr (value / 256 ^ position mod 256).

Lemma big_endian_bytes : forall count value,
  bytes_of (big_endian count value) = map (fun position => byte_of_number value (Z.of_nat position)) (rev (seq 0 count)).
Proof.
  intros. unfold bytes_of, big_endian. rewrite map_map. apply map_ext. intros position. unfold byte_of_number.
  rewrite Z2Nat.id by (apply Z.mod_pos_bound; lia). reflexivity.
Qed.

Lemma big_endian_length : forall count value, Zlength (bytes_of (big_endian count value)) = Z.of_nat count.
Proof. intros. rewrite big_endian_bytes, Zlength_map, Zlength_correct, length_rev, length_seq. reflexivity. Qed.

Lemma Znth_big_endian : forall count value index, 0 <= index < Z.of_nat count ->
  Znth index (bytes_of (big_endian count value)) = byte_of_number value (Z.of_nat count - 1 - index).
Proof.
  intros count value index inside. rewrite big_endian_bytes.
  rewrite Znth_map by (rewrite Zlength_correct, length_rev, length_seq; lia).
  f_equal. unfold Znth. destruct (Z_lt_dec index 0); [lia |].
  rewrite rev_nth by (rewrite length_seq; lia). rewrite length_seq, seq_nth by lia. lia.
Qed.

(* What `(unsigned char)(value >> 8 * position)` stores, for a word of 32 bits and for one of 64. *)
Lemma byte_of_word : forall (value : int) position shift, 0 <= position < 4 -> shift = 8 * position ->
  Vint (Int.zero_ext 8 (Int.shru value (Int.repr shift))) = Vubyte (byte_of_number (Int.unsigned value) position).
Proof.
  intros value position shift inside shift_is. subst shift. unfold Vubyte, byte_of_number. f_equal.
  rewrite Int.shru_div_two_p, two_p_correct, Int.unsigned_repr by rep_lia.
  rewrite Int.zero_ext_and by lia. rewrite two_p_correct.
  replace (2 ^ (8 * position)) with (256 ^ position) by (rewrite Z.pow_mul_r by lia; reflexivity).
  pose proof (Int.unsigned_range value). assert (0 < 256 ^ position) by (apply Z.pow_pos_nonneg; lia).
  assert (quotient_bound : 0 <= Int.unsigned value / 256 ^ position <= Int.max_unsigned).
  { split; [apply Z.div_pos; lia |]. apply Z.div_le_upper_bound; [lia |]. unfold Int.max_unsigned. nia. }
  rewrite and_repr. f_equal. change (2 ^ 8 - 1) with (Z.ones 8). rewrite Z.land_ones by lia.
  rewrite Byte.unsigned_repr; [reflexivity |].
  pose proof (Z.mod_pos_bound (Int.unsigned value / 256 ^ position) 256 ltac:(lia)). rep_lia.
Qed.

(* The same without a shift: the last byte. *)
Lemma last_byte_of_word : forall value : int,
  Vint (Int.zero_ext 8 value) = Vubyte (byte_of_number (Int.unsigned value) 0).
Proof.
  intros. rewrite <- (byte_of_word value 0 0) by lia. rewrite Int.shru_zero. reflexivity.
Qed.

Lemma byte_of_long : forall value position shift, 0 <= value < 2 ^ 64 -> 0 <= position < 8 -> shift = 8 * position ->
  Vint (Int.zero_ext 8 (Int.repr (Int64.unsigned (Int64.shru (Int64.repr value) (Int64.repr shift)))))
  = Vubyte (byte_of_number value position).
Proof.
  intros value position shift value_range inside shift_is. subst shift. unfold Vubyte, byte_of_number. f_equal.
  change (2 ^ 64) with Int64.modulus in value_range.
  rewrite Int64.shru_div_two_p, two_p_correct, (Int64.unsigned_repr (8 * position)), (Int64.unsigned_repr value) by rep_lia.
  replace (2 ^ (8 * position)) with (256 ^ position) by (rewrite Z.pow_mul_r by lia; reflexivity).
  assert (0 < 256 ^ position) by (apply Z.pow_pos_nonneg; lia).
  assert (quotient_bound : 0 <= value / 256 ^ position <= Int64.max_unsigned).
  { split; [apply Z.div_pos; lia |]. apply Z.div_le_upper_bound; [lia |]. unfold Int64.max_unsigned. nia. }
  rewrite Int64.unsigned_repr by exact quotient_bound.
  rewrite Int.zero_ext_and by lia. rewrite two_p_correct, and_repr. f_equal.
  change (2 ^ 8 - 1) with (Z.ones 8). rewrite Z.land_ones by lia. rewrite Byte.unsigned_repr; [reflexivity |].
  pose proof (Z.mod_pos_bound (value / 256 ^ position) 256 ltac:(lia)). rep_lia.
Qed.
