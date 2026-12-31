(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The words of a block and the next words of the schedule: the C computes those of FIPS 180-4, sections
   3.1 and 6.2.2, step 1. *)

Require Import VST.floyd.proofauto.
From ShrincsC Require Import library.
From ShrincsProofsC Require Import SpecificationSha256 ProgramSha256.
Local Open Scope Z_scope.

(* ---- Four bytes ---- *)

(* Shifts and unions of bytes in separate places are the sum the specification writes. *)
Lemma word_of_four_bytes : forall b0 b1 b2 b3 : byte,
  Int.or (Int.or (Int.or (Int.shl (Int.repr (Byte.unsigned b0)) (Int.repr 24))
      (Int.shl (Int.repr (Byte.unsigned b1)) (Int.repr 16)))
    (Int.shl (Int.repr (Byte.unsigned b2)) (Int.repr 8))) (Int.repr (Byte.unsigned b3))
  = word_of_bytes (byte_values [b0; b1; b2; b3]).
Proof.
  intros. unfold word_of_bytes, byte_values. cbn [map fold_left].
  pose proof (Byte.unsigned_range b0). pose proof (Byte.unsigned_range b1).
  pose proof (Byte.unsigned_range b2). pose proof (Byte.unsigned_range b3).
  change Byte.modulus with 256 in *.
  rewrite !Z2Nat.id by lia.
  rewrite !Int.shl_mul_two_p, !two_p_correct, !Int.unsigned_repr by rep_lia.
  rewrite !mul_repr, !or_repr. f_equal.
  assert (disjoint_sum : forall high low width, 0 <= width -> 0 <= low < 2 ^ width ->
    Z.lor (high * 2 ^ width) low = high * 2 ^ width + low).
  { intros high low width width_nonnegative low_small.
    assert (no_common_bit : Z.land (high * 2 ^ width) low = 0).
    { replace low with (Z.land (Z.ones width) low) at 1
        by (rewrite Z.land_comm, Z.land_ones by lia; apply Z.mod_small; lia).
      rewrite Z.land_assoc, Z.land_ones, Z_mod_mult by lia. apply Z.land_0_l. }
    rewrite <- Z.lxor_lor by exact no_common_bit.
    rewrite <- Z.add_nocarry_lxor by exact no_common_bit. reflexivity. }
  rewrite (disjoint_sum _ (Byte.unsigned b1 * 2 ^ 16) 24) by (try change (2 ^ 24) with (256 * 2 ^ 16); lia).
  replace (Byte.unsigned b0 * 2 ^ 24 + Byte.unsigned b1 * 2 ^ 16)
    with ((Byte.unsigned b0 * 256 + Byte.unsigned b1) * 2 ^ 16) by lia.
  rewrite (disjoint_sum _ (Byte.unsigned b2 * 2 ^ 8) 16) by (try change (2 ^ 16) with (256 * 2 ^ 8); lia).
  replace ((Byte.unsigned b0 * 256 + Byte.unsigned b1) * 2 ^ 16 + Byte.unsigned b2 * 2 ^ 8)
    with (((Byte.unsigned b0 * 256 + Byte.unsigned b1) * 256 + Byte.unsigned b2) * 2 ^ 8) by lia.
  rewrite (disjoint_sum _ (Byte.unsigned b3) 8) by (try change (2 ^ 8) with 256; lia).
  change (2 ^ 8) with 256. lia.
Qed.

Lemma four_bytes_of_block : forall (block : list byte) first, 0 <= first -> first + 4 <= Zlength block ->
  sublist first (first + 4) block
  = [Znth first block; Znth (first + 1) block; Znth (first + 2) block; Znth (first + 3) block].
Proof.
  intros block first nonnegative inside.
  apply Znth_eq_ext; [rewrite Zlength_sublist by lia; rewrite !Zlength_cons, Zlength_nil; lia |].
  intros position position_inside. rewrite Zlength_sublist in position_inside by lia.
  rewrite Znth_sublist by lia.
  assert (cases : position = 0 \/ position = 1 \/ position = 2 \/ position = 3) by lia.
  decompose [or] cases; subst position; rewrite (Z.add_comm _ first), ?Z.add_0_r; reflexivity.
Qed.

Lemma byte_is_a_byte : forall value, is_int I8 Unsigned (Vubyte value).
Proof.
  intros. simpl. pose proof (Byte.unsigned_range_2 value).
  rewrite Int.unsigned_repr by rep_lia. rep_lia.
Qed.

Lemma body_block_word : semax_body Vprog Gprog f_shrincs_block_word block_word_spec.
Proof.
  start_function.
  do 4 (forward; [entailer!; apply byte_is_a_byte |]; rewrite Znth_map by lia).
  forward.
  entailer!.
  rewrite four_bytes_of_block by lia. rewrite <- word_of_four_bytes. reflexivity.
Qed.

(* ---- The sixteen words of a block ---- *)

Lemma block_words_are : forall block, Zlength block = 64 ->
  block_words (byte_values block)
  = map (fun position => word_of_bytes (byte_values (sublist (4 * position) (4 * position + 4) block)))
      [0; 1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 11; 12; 13; 14; 15].
Proof.
  intros block block_length.
  assert (nat_length : length block = 64%nat) by (rewrite Zlength_correct in block_length; lia).
  do 64 (destruct block as [| ? block]; [discriminate nat_length |]).
  destruct block; [reflexivity | discriminate nat_length].
Qed.

Lemma body_block_words : semax_body Vprog Gprog f_shrincs_block_words block_words_spec.
Proof.
  start_function.
  forward_call (block_pointer, block_share, block, 0). forward.
  forward_call (block_pointer, block_share, block, 4). forward.
  forward_call (block_pointer, block_share, block, 8). forward.
  forward_call (block_pointer, block_share, block, 12). forward.
  forward_call (block_pointer, block_share, block, 16). forward.
  forward_call (block_pointer, block_share, block, 20). forward.
  forward_call (block_pointer, block_share, block, 24). forward.
  forward_call (block_pointer, block_share, block, 28). forward.
  forward_call (block_pointer, block_share, block, 32). forward.
  forward_call (block_pointer, block_share, block, 36). forward.
  forward_call (block_pointer, block_share, block, 40). forward.
  forward_call (block_pointer, block_share, block, 44). forward.
  forward_call (block_pointer, block_share, block, 48). forward.
  forward_call (block_pointer, block_share, block, 52). forward.
  forward_call (block_pointer, block_share, block, 56). forward.
  forward_call (block_pointer, block_share, block, 60). forward.
  entailer!. apply derives_refl'. f_equal. rewrite block_words_are by assumption. reflexivity.
Qed.

(* ---- The next sixteen words of the schedule ---- *)

(* The word that follows a list ending with sixteen known words. *)
Lemma next_schedule_word_after : forall before w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15,
  next_schedule_word (before ++ [w0; w1; w2; w3; w4; w5; w6; w7; w8; w9; w10; w11; w12; w13; w14; w15])
  = Int.add (Int.add (Int.add (small_sigma_1 w14) w9) (small_sigma_0 w1)) w0.
Proof.
  intros. unfold next_schedule_word. rewrite length_app. cbn [length].
  rewrite !app_nth2 by lia.
  replace (length before + 16 - 2 - length before)%nat with 14%nat by lia.
  replace (length before + 16 - 7 - length before)%nat with 9%nat by lia.
  replace (length before + 16 - 15 - length before)%nat with 1%nat by lia.
  replace (length before + 16 - 16 - length before)%nat with 0%nat by lia.
  reflexivity.
Qed.

(* One more word: the first of the last sixteen joins what is before them. *)
Lemma extended_step : forall before w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 next count,
  next = Int.add (Int.add (Int.add (small_sigma_1 w14) w9) (small_sigma_0 w1)) w0 ->
  extended (before ++ [w0; w1; w2; w3; w4; w5; w6; w7; w8; w9; w10; w11; w12; w13; w14; w15]) (S count)
  = extended ((before ++ [w0]) ++ [w1; w2; w3; w4; w5; w6; w7; w8; w9; w10; w11; w12; w13; w14; w15; next]) count.
Proof.
  intros. cbn [extended]. rewrite next_schedule_word_after, <- H, <- !app_assoc. reflexivity.
Qed.

Lemma sixteen_elements : forall ring : list int, Zlength ring = 16 ->
  exists w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15,
    ring = [w0; w1; w2; w3; w4; w5; w6; w7; w8; w9; w10; w11; w12; w13; w14; w15].
Proof.
  intros ring ring_length.
  assert (nat_length : length ring = 16%nat) by (rewrite Zlength_correct in ring_length; lia).
  do 16 (destruct ring as [| ? ring]; [discriminate nat_length |]).
  destruct ring; [| discriminate nat_length]. repeat eexists.
Qed.

(* One word: the four it depends on, its value under a name, and the ring with it. *)
Ltac next_word_of_the_code sixteen_back fifteen_back seven_back two_back next :=
  do 4 forward;
  forward_call (sixteen_back, fifteen_back, seven_back, two_back);
  remember (Int.add (Int.add (Int.add (small_sigma_1 two_back) seven_back) (small_sigma_0 fifteen_back))
    sixteen_back) as next eqn: ?next_is;
  forward;
  match goal with |- context [upd_Znth ?place ?ring ?value] =>
    let written := eval compute in (upd_Znth place ring value) in
    change (upd_Znth place ring value) with written end.

Lemma body_next_sixteen_words :
  semax_body Vprog Gprog f_shrincs_next_sixteen_words next_sixteen_words_spec.
Proof.
  start_function.
  destruct (sixteen_elements ring H) as
    (w0 & w1 & w2 & w3 & w4 & w5 & w6 & w7 & w8 & w9 & w10 & w11 & w12 & w13 & w14 & w15 & ->).
  cbn [map].
  next_word_of_the_code w0 w1 w9 w14 n0.
  next_word_of_the_code w1 w2 w10 w15 n1.
  next_word_of_the_code w2 w3 w11 n0 n2.
  next_word_of_the_code w3 w4 w12 n1 n3.
  next_word_of_the_code w4 w5 w13 n2 n4.
  next_word_of_the_code w5 w6 w14 n3 n5.
  next_word_of_the_code w6 w7 w15 n4 n6.
  next_word_of_the_code w7 w8 n0 n5 n7.
  next_word_of_the_code w8 w9 n1 n6 n8.
  next_word_of_the_code w9 w10 n2 n7 n9.
  next_word_of_the_code w10 w11 n3 n8 n10.
  next_word_of_the_code w11 w12 n4 n9 n11.
  next_word_of_the_code w12 w13 n5 n10 n12.
  next_word_of_the_code w13 w14 n6 n11 n13.
  next_word_of_the_code w14 w15 n7 n12 n14.
  next_word_of_the_code w15 n0 n8 n13 n15.
  assert (ring_is : next_sixteen [w0; w1; w2; w3; w4; w5; w6; w7; w8; w9; w10; w11; w12; w13; w14; w15]
    = [n0; n1; n2; n3; n4; n5; n6; n7; n8; n9; n10; n11; n12; n13; n14; n15]).
  { unfold next_sixteen. change ([w0; w1; w2; w3; w4; w5; w6; w7; w8; w9; w10; w11; w12; w13; w14; w15])
      with (@nil word ++ [w0; w1; w2; w3; w4; w5; w6; w7; w8; w9; w10; w11; w12; w13; w14; w15]).
    rewrite (extended_step _ w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 n0) by assumption.
    rewrite (extended_step _ w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 n0 n1) by assumption.
    rewrite (extended_step _ w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 n0 n1 n2) by assumption.
    rewrite (extended_step _ w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 n0 n1 n2 n3) by assumption.
    rewrite (extended_step _ w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 n0 n1 n2 n3 n4) by assumption.
    rewrite (extended_step _ w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 n0 n1 n2 n3 n4 n5) by assumption.
    rewrite (extended_step _ w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 n0 n1 n2 n3 n4 n5 n6) by assumption.
    rewrite (extended_step _ w7 w8 w9 w10 w11 w12 w13 w14 w15 n0 n1 n2 n3 n4 n5 n6 n7) by assumption.
    rewrite (extended_step _ w8 w9 w10 w11 w12 w13 w14 w15 n0 n1 n2 n3 n4 n5 n6 n7 n8) by assumption.
    rewrite (extended_step _ w9 w10 w11 w12 w13 w14 w15 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9) by assumption.
    rewrite (extended_step _ w10 w11 w12 w13 w14 w15 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10) by assumption.
    rewrite (extended_step _ w11 w12 w13 w14 w15 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11) by assumption.
    rewrite (extended_step _ w12 w13 w14 w15 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12) by assumption.
    rewrite (extended_step _ w13 w14 w15 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13) by assumption.
    rewrite (extended_step _ w14 w15 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14) by assumption.
    rewrite (extended_step _ w15 n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 n15) by assumption.
    reflexivity. }
  clear - SH ring_is.
  entailer!. rewrite ring_is. apply derives_refl.
Qed.
