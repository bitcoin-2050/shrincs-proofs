(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The compression of the C, of one block and of two at once, is the one of FIPS 180-4, section 6.2.2. *)

Require Import VST.floyd.proofauto.
From ShrincsC Require Import library.
From ShrincsProofsC Require Import SpecificationSha256 ProgramSha256 VerifSha256Rounds.
Local Open Scope Z_scope.

(* ---- Rounds and schedule, sixteen by sixteen ---- *)

Lemma rounds_from_app : forall front first words back, 0 <= first -> first + Zlength front <= 64 ->
  rounds_from first words (front ++ back)
  = rounds_from (first + Zlength front) (rounds_from first words front) back.
Proof.
  induction front as [| value front induction_hypothesis]; intros first words back nonnegative inside.
  - rewrite rounds_from_nil, Zlength_nil, Z.add_0_r. reflexivity.
  - rewrite Zlength_cons in *. pose proof (Zlength_nonneg front).
    rewrite <- app_comm_cons, !rounds_from_cons by lia.
    rewrite induction_hypothesis by lia. f_equal; lia.
Qed.

Lemma extended_schedule : forall more words done,
  extended (schedule words done) more = schedule words (done + more).
Proof.
  induction more as [| more induction_hypothesis]; intros words done.
  - rewrite Nat.add_0_r. reflexivity.
  - cbn [extended]. change (schedule words done ++ [next_schedule_word (schedule words done)])
      with (schedule words (S done)).
    rewrite induction_hypothesis. f_equal. lia.
Qed.

Lemma extended_length : forall count words, length (extended words count) = (length words + count)%nat.
Proof.
  induction count as [| count induction_hypothesis]; intros words; cbn [extended]; [lia |].
  rewrite induction_hypothesis, length_app. cbn [length]. lia.
Qed.

(* The words that follow depend on the last sixteen alone. *)
Lemma next_word_of_the_end : forall before ring, (16 <= length ring)%nat ->
  next_schedule_word (before ++ ring) = next_schedule_word ring.
Proof.
  intros before ring long_enough. unfold next_schedule_word. rewrite length_app.
  rewrite !app_nth2 by lia.
  replace (length before + length ring - 2 - length before)%nat with (length ring - 2)%nat by lia.
  replace (length before + length ring - 7 - length before)%nat with (length ring - 7)%nat by lia.
  replace (length before + length ring - 15 - length before)%nat with (length ring - 15)%nat by lia.
  replace (length before + length ring - 16 - length before)%nat with (length ring - 16)%nat by lia.
  reflexivity.
Qed.

Lemma extended_of_the_end : forall count before ring, (16 <= length ring)%nat ->
  extended (before ++ ring) count = before ++ extended ring count.
Proof.
  induction count as [| count induction_hypothesis]; intros before ring long_enough; cbn [extended]; [reflexivity |].
  rewrite next_word_of_the_end, <- app_assoc by exact long_enough.
  apply induction_hypothesis. rewrite length_app. lia.
Qed.

(* The next ring, after the words before it. *)
Lemma next_ring : forall before ring, Zlength ring = 16 ->
  extended (before ++ ring) 16 = (before ++ ring) ++ next_sixteen ring.
Proof.
  intros before ring ring_length.
  assert (nat_length : length ring = 16%nat) by (rewrite Zlength_correct in ring_length; lia).
  rewrite extended_of_the_end by lia. rewrite <- app_assoc. f_equal.
  assert (starts_with_ring : forall count, firstn 16 (schedule ring count) = ring).
  { induction count as [| count induction_hypothesis]; cbn [schedule].
    - apply firstn_all2. lia.
    - assert (count_length : length (schedule ring count) = (16 + count)%nat)
        by (pose proof (extended_schedule count ring 0) as same_words; cbn [schedule Nat.add] in same_words;
            rewrite <- same_words, extended_length; lia).
      rewrite List.firstn_app, induction_hypothesis, count_length.
      replace (16 - (16 + count))%nat with 0%nat by lia. rewrite firstn_O, app_nil_r. reflexivity. }
  unfold next_sixteen. rewrite <- (firstn_skipn 16 (extended ring 16)) at 1. f_equal.
  change (extended ring 16) with (extended (schedule ring 0) 16). rewrite extended_schedule.
  apply starts_with_ring.
Qed.

Lemma next_sixteen_length : forall ring, Zlength ring = 16 -> Zlength (next_sixteen ring) = 16.
Proof.
  intros ring ring_length. unfold next_sixteen. rewrite Zlength_correct in *.
  rewrite length_skipn, extended_length. lia.
Qed.

Lemma block_words_length : forall block, Zlength (block_words (byte_values block)) = 16.
Proof. intros. rewrite Zlength_correct. unfold block_words. rewrite length_map. reflexivity. Qed.

(* The four rings of a block are its schedule, and the 64 rounds go through them in order. *)
Lemma compress_by_rings : forall hash block ring0 ring1 ring2 ring3,
  Zlength ring0 = 16 -> ring0 = block_words block ->
  ring1 = next_sixteen ring0 -> ring2 = next_sixteen ring1 -> ring3 = next_sixteen ring2 ->
  added hash (rounds_from 48 (rounds_from 32 (rounds_from 16 (rounds_from 0 hash ring0) ring1) ring2) ring3)
  = compress hash (block_words block).
Proof.
  intros hash block ring0 ring1 ring2 ring3 length0 ring0_is ring1_is ring2_is ring3_is.
  assert (length1 : Zlength ring1 = 16) by (subst ring1; apply next_sixteen_length, length0).
  assert (length2 : Zlength ring2 = 16) by (subst ring2; apply next_sixteen_length, length1).
  assert (whole_schedule : schedule ring0 48 = ((ring0 ++ ring1) ++ ring2) ++ ring3).
  { change 48%nat with (32 + 16)%nat. rewrite <- extended_schedule.
    change 32%nat with (16 + 16)%nat. rewrite <- extended_schedule.
    change 16%nat with (0 + 16)%nat at 1. rewrite <- extended_schedule. cbn [schedule].
    change ring0 with ([] ++ ring0) at 1. rewrite next_ring, <- ring1_is by exact length0. cbn [app].
    rewrite next_ring, <- ring2_is by exact length1.
    rewrite next_ring, <- ring3_is by exact length2. reflexivity. }
  unfold compress. rewrite <- ring0_is, whole_schedule.
  change (rounds hash) with (rounds_from 0 hash).
  rewrite !rounds_from_app by (rewrite ?Zlength_app; lia).
  rewrite !Zlength_app, length0, length1, length2. reflexivity.
Qed.

(* ---- The C ---- *)

Lemma body_start_working : semax_body Vprog Gprog f_shrincs_start_working start_working_spec.
Proof.
  start_function. destruct hash as [a b c d e f g h].
  unfold stored_words. cbn [word_a word_b word_c word_d word_e word_f word_g word_h map].
  do 16 forward.
  entailer!.
Qed.

Lemma body_add_working : semax_body Vprog Gprog f_shrincs_add_working add_working_spec.
Proof.
  start_function. destruct hash as [a b c d e f g h]. destruct words as [a1 b1 c1 d1 e1 f1 g1 h1].
  unfold stored_words. cbn [word_a word_b word_c word_d word_e word_f word_g word_h map].
  do 24 forward.
  entailer!. unfold added. cbn [word_a word_b word_c word_d word_e word_f word_g word_h].
  rewrite (Int.add_commut a a1), (Int.add_commut b b1), (Int.add_commut c c1), (Int.add_commut d d1),
    (Int.add_commut e e1), (Int.add_commut f f1), (Int.add_commut g g1), (Int.add_commut h h1).
  apply derives_refl.
Qed.

(* Eight rounds on each half of the ring are the sixteen rounds. *)
Lemma halves_are_the_rounds : forall first words ring, Zlength ring = 16 -> 0 <= first <= 48 ->
  rounds_from (first + 8) (rounds_from first words (sublist 0 (0 + 8) ring)) (sublist 8 (8 + 8) ring)
  = rounds_from first words ring.
Proof.
  intros first words ring ring_length inside.
  assert (front_length : Zlength (sublist 0 (0 + 8) ring) = 8) by (rewrite Zlength_sublist; lia).
  rewrite <- front_length at 1. rewrite <- rounds_from_app by lia.
  rewrite <- sublist_split by lia. rewrite sublist_same by lia. reflexivity.
Qed.

Lemma body_sixteen_rounds : semax_body Vprog Gprog f_shrincs_sixteen_rounds sixteen_rounds_spec.
Proof.
  start_function.
  forward_call (working_pointer, ring_pointer, working_share, ring_share, words, ring, 0, first_round, gv).
  forward_call (working_pointer, ring_pointer, working_share, ring_share,
    rounds_from first_round words (sublist 0 (0 + 8) ring), ring, 8, first_round + 8, gv).
  rewrite halves_are_the_rounds by assumption. entailer!.
Qed.

Lemma body_compress_block : semax_body Vprog Gprog f_shrincs_compress_block_portable compress_block_spec.
Proof.
  start_function.
  forward_call (v_ring, block_pointer, Tsh, block_share, block).
  remember (block_words (byte_values block)) as ring0 eqn: ring0_is.
  assert (length0 : Zlength ring0 = 16) by (subst ring0; apply block_words_length).
  forward_call (v_working, state_pointer, Tsh, state_share, hash).
  forward_call (v_working, v_ring, Tsh, Tsh, hash, ring0, 0, gv).
  forward_call (v_ring, Tsh, ring0).
  remember (next_sixteen ring0) as ring1 eqn: ring1_is.
  assert (length1 : Zlength ring1 = 16) by (subst ring1; apply next_sixteen_length, length0).
  forward_call (v_working, v_ring, Tsh, Tsh, rounds_from 0 hash ring0, ring1, 16, gv).
  forward_call (v_ring, Tsh, ring1).
  remember (next_sixteen ring1) as ring2 eqn: ring2_is.
  assert (length2 : Zlength ring2 = 16) by (subst ring2; apply next_sixteen_length, length1).
  forward_call (v_working, v_ring, Tsh, Tsh, rounds_from 16 (rounds_from 0 hash ring0) ring1, ring2, 32, gv).
  forward_call (v_ring, Tsh, ring2).
  remember (next_sixteen ring2) as ring3 eqn: ring3_is.
  assert (length3 : Zlength ring3 = 16) by (subst ring3; apply next_sixteen_length, length2).
  forward_call (v_working, v_ring, Tsh, Tsh,
    rounds_from 32 (rounds_from 16 (rounds_from 0 hash ring0) ring1) ring2, ring3, 48, gv).
  forward_call (state_pointer, v_working, state_share, Tsh, hash,
    rounds_from 48 (rounds_from 32 (rounds_from 16 (rounds_from 0 hash ring0) ring1) ring2) ring3).
  rewrite (compress_by_rings hash (byte_values block) ring0 ring1 ring2 ring3), <- ring0_is by assumption.
  clear - SH SH0.
  entailer!.
Qed.

(* ---- Two blocks at once: each has its own words ---- *)

Lemma body_sixteen_rounds_of_both :
  semax_body Vprog Gprog f_shrincs_sixteen_rounds_of_both sixteen_rounds_of_both_spec.
Proof.
  start_function.
  forward_call (working_a, ring_a, share_a, ring_share_a, words_a, schedule_a, 0, first_round, gv).
  forward_call (working_b, ring_b, share_b, ring_share_b, words_b, schedule_b, 0, first_round, gv).
  forward_call (working_a, ring_a, share_a, ring_share_a,
    rounds_from first_round words_a (sublist 0 (0 + 8) schedule_a), schedule_a, 8, first_round + 8, gv).
  forward_call (working_b, ring_b, share_b, ring_share_b,
    rounds_from first_round words_b (sublist 0 (0 + 8) schedule_b), schedule_b, 8, first_round + 8, gv).
  rewrite !halves_are_the_rounds by assumption. entailer!.
Qed.

Lemma body_compress_two_blocks :
  semax_body Vprog Gprog f_shrincs_compress_two_blocks_portable compress_two_blocks_spec.
Proof.
  start_function.
  forward_call (v_first_ring, block_pointer_a, Tsh, block_share_a, block_a).
  forward_call (v_second_ring, block_pointer_b, Tsh, block_share_b, block_b).
  remember (block_words (byte_values block_a)) as a0 eqn: a0_is.
  remember (block_words (byte_values block_b)) as b0 eqn: b0_is.
  assert (length_a0 : Zlength a0 = 16) by (subst a0; apply block_words_length).
  assert (length_b0 : Zlength b0 = 16) by (subst b0; apply block_words_length).
  forward_call (v_first_working, state_a, Tsh, share_a, hash_a).
  forward_call (v_second_working, state_b, Tsh, share_b, hash_b).
  forward_call (v_first_working, v_second_working, v_first_ring, v_second_ring, Tsh, Tsh, Tsh, Tsh,
    hash_a, hash_b, a0, b0, 0, gv).
  forward_call (v_first_ring, Tsh, a0).
  forward_call (v_second_ring, Tsh, b0).
  remember (next_sixteen a0) as a1 eqn: a1_is.
  assert (length_a1 : Zlength a1 = 16) by (subst a1; apply next_sixteen_length, length_a0).
  remember (next_sixteen b0) as b1 eqn: b1_is.
  assert (length_b1 : Zlength b1 = 16) by (subst b1; apply next_sixteen_length, length_b0).
  forward_call (v_first_working, v_second_working, v_first_ring, v_second_ring, Tsh, Tsh, Tsh, Tsh,
    (rounds_from 0 hash_a a0), (rounds_from 0 hash_b b0), a1, b1, 16, gv).
  forward_call (v_first_ring, Tsh, a1).
  forward_call (v_second_ring, Tsh, b1).
  remember (next_sixteen a1) as a2 eqn: a2_is.
  assert (length_a2 : Zlength a2 = 16) by (subst a2; apply next_sixteen_length, length_a1).
  remember (next_sixteen b1) as b2 eqn: b2_is.
  assert (length_b2 : Zlength b2 = 16) by (subst b2; apply next_sixteen_length, length_b1).
  forward_call (v_first_working, v_second_working, v_first_ring, v_second_ring, Tsh, Tsh, Tsh, Tsh,
    (rounds_from 16 (rounds_from 0 hash_a a0) a1), (rounds_from 16 (rounds_from 0 hash_b b0) b1), a2, b2, 32, gv).
  forward_call (v_first_ring, Tsh, a2).
  forward_call (v_second_ring, Tsh, b2).
  remember (next_sixteen a2) as a3 eqn: a3_is.
  assert (length_a3 : Zlength a3 = 16) by (subst a3; apply next_sixteen_length, length_a2).
  remember (next_sixteen b2) as b3 eqn: b3_is.
  assert (length_b3 : Zlength b3 = 16) by (subst b3; apply next_sixteen_length, length_b2).
  forward_call (v_first_working, v_second_working, v_first_ring, v_second_ring, Tsh, Tsh, Tsh, Tsh,
    (rounds_from 32 (rounds_from 16 (rounds_from 0 hash_a a0) a1) a2), (rounds_from 32 (rounds_from 16 (rounds_from 0 hash_b b0) b1) b2), a3, b3, 48, gv).
  forward_call (state_a, v_first_working, share_a, Tsh, hash_a, (rounds_from 48 (rounds_from 32 (rounds_from 16 (rounds_from 0 hash_a a0) a1) a2) a3)).
  forward_call (state_b, v_second_working, share_b, Tsh, hash_b, (rounds_from 48 (rounds_from 32 (rounds_from 16 (rounds_from 0 hash_b b0) b1) b2) b3)).
  rewrite (compress_by_rings hash_a (byte_values block_a) a0 a1 a2 a3), <- a0_is by assumption.
  rewrite (compress_by_rings hash_b (byte_values block_b) b0 b1 b2 b3), <- b0_is by assumption.
  clear - SH SH0 SH1 SH2.
  entailer!.
Qed.
