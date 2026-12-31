(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* Eight rounds of the C are eight rounds of FIPS 180-4, section 6.2.2, step 3. *)

Require Import VST.floyd.proofauto.
From ShrincsC Require Import library.
From ShrincsProofsC Require Import SpecificationSha256 ProgramSha256.
Local Open Scope Z_scope.

(* ---- The rounds of the specification, one at a time ---- *)

Lemma constants_length : Zlength round_constants = 64.
Proof. reflexivity. Qed.

Lemma rounds_from_cons : forall first words value rest, 0 <= first < 64 ->
  rounds_from first words (value :: rest)
  = rounds_from (first + 1) (round words (Znth first round_constants) value) rest.
Proof.
  intros first words value rest inside. unfold rounds_from.
  assert (split_constants : skipn (Z.to_nat first) round_constants
    = Znth first round_constants :: skipn (Z.to_nat (first + 1)) round_constants).
  { replace (Z.to_nat (first + 1)) with (S (Z.to_nat first)) by lia.
    unfold Znth. destruct (Z_lt_dec first 0) as [negative | _]; [lia |].
    assert (in_list : (Z.to_nat first < length round_constants)%nat) by (change (length round_constants) with 64%nat; lia).
    clear inside. revert in_list. generalize (Z.to_nat first). intros position in_list.
    generalize dependent position. induction round_constants as [| constant others induction_hypothesis].
    - intros. simpl in in_list. lia.
    - intros [| position] in_list; [reflexivity |].
      simpl in in_list. apply (induction_hypothesis position). lia. }
  rewrite split_constants. reflexivity.
Qed.

Lemma rounds_from_nil : forall first words, rounds_from first words [] = words.
Proof. intros. unfold rounds_from. destruct (skipn _ _); reflexivity. Qed.

(* One round of the code writes d, the next e, and h, the next a. *)
Lemma one_round : forall first a b c d e f g h value rest next_e next_a, 0 <= first < 64 ->
  next_e = Int.add d (temporary_1 e f g h (Int.add value (Znth first round_constants))) ->
  next_a = Int.add (temporary_1 e f g h (Int.add value (Znth first round_constants))) (temporary_2 a b c) ->
  rounds_from first (HashWords a b c d e f g h) (value :: rest)
  = rounds_from (first + 1) (HashWords next_a a b c next_e e f g) rest.
Proof.
  intros first a b c d e f g h value rest next_e next_a inside next_e_is next_a_is.
  rewrite rounds_from_cons by exact inside. f_equal. unfold round. cbn [word_a word_b word_c word_d word_e word_f word_g word_h].
  assert (same_t1 : Int.add (Int.add (Int.add (Int.add h (big_sigma_1 e)) (choose e f g)) (Znth first round_constants)) value
    = temporary_1 e f g h (Int.add value (Znth first round_constants))).
  { unfold temporary_1. rewrite !Int.add_assoc. do 3 f_equal. apply Int.add_commut. }
  rewrite same_t1, next_e_is, next_a_is. reflexivity.
Qed.

(* The eight words the code reads. *)
Lemma eight_words_of_ring : forall (ring : list int) first, 0 <= first -> first + 8 <= Zlength ring ->
  sublist first (first + 8) ring
  = [Znth first ring; Znth (first + 1) ring; Znth (first + 2) ring; Znth (first + 3) ring;
     Znth (first + 4) ring; Znth (first + 5) ring; Znth (first + 6) ring; Znth (first + 7) ring].
Proof.
  intros ring first nonnegative inside.
  apply Znth_eq_ext; [rewrite Zlength_sublist by lia; rewrite !Zlength_cons, Zlength_nil; lia |].
  intros position position_inside. rewrite Zlength_sublist in position_inside by lia.
  rewrite Znth_sublist by lia.
  assert (cases : position = 0 \/ position = 1 \/ position = 2 \/ position = 3 \/ position = 4 \/ position = 5
    \/ position = 6 \/ position = 7) by lia.
  decompose [or] cases; subst position; rewrite (Z.add_comm _ first), ?Z.add_0_r; reflexivity.
Qed.

(* ---- The C ---- *)

(* One round: the word and the constant it reads, T1, the next e, T2, the next a. Each new value gets a
   name, so that the state stays as small after eight rounds as before the first. *)
Ltac round_of_the_code e f g h a b c d ring position number next_e next_a :=
  match goal with constants : list word |- _ =>
    assert (0 <= number < Zlength constants) by lia;
    assert (0 <= position < 16) by lia;
    forward; forward;
    let t1 := fresh "t1" in
    forward_call (e, f, g, h, Int.add (Znth position ring) (Znth number constants));
    remember (temporary_1 e f g h (Int.add (Znth position ring) (Znth number constants))) as t1 eqn: ?t1_is;
    forward; forward;
    remember (Int.add d t1) as next_e eqn: ?next_e_is;
    forward_call (a, b, c); forward;
    remember (Int.add t1 (temporary_2 a b c)) as next_a eqn: ?next_a_is;
    subst t1
  end.

Lemma body_eight_rounds : semax_body Vprog Gprog f_shrincs_eight_rounds eight_rounds_spec.
Proof.
  start_function. unfold constants_in_memory.
  destruct words as [a b c d e f g h].
  unfold stored_words at 1. cbn [word_a word_b word_c word_d word_e word_f word_g word_h map].
  assert (enough_constants : Zlength round_constants = 64) by reflexivity.
  remember round_constants as constants eqn: constants_are.
  do 8 (forward; match goal with |- context [temp _ (Znth ?place (?first :: ?rest))] =>
    let value := eval cbv in (Znth place (first :: rest)) in change (Znth place (first :: rest)) with value end).
  round_of_the_code e f g h a b c d ring (first_word) (first_round) e1 a1.
  round_of_the_code e1 e f g a1 a b c ring (first_word + 1) (first_round + 1) e2 a2.
  round_of_the_code e2 e1 e f a2 a1 a b ring (first_word + 2) (first_round + 2) e3 a3.
  round_of_the_code e3 e2 e1 e a3 a2 a1 a ring (first_word + 3) (first_round + 3) e4 a4.
  round_of_the_code e4 e3 e2 e1 a4 a3 a2 a1 ring (first_word + 4) (first_round + 4) e5 a5.
  round_of_the_code e5 e4 e3 e2 a5 a4 a3 a2 ring (first_word + 5) (first_round + 5) e6 a6.
  round_of_the_code e6 e5 e4 e3 a6 a5 a4 a3 ring (first_word + 6) (first_round + 6) e7 a7.
  round_of_the_code e7 e6 e5 e4 a7 a6 a5 a4 ring (first_word + 7) (first_round + 7) e8 a8.
  assert (eight_rounds_are : rounds_from first_round (HashWords a b c d e f g h)
    (sublist first_word (first_word + 8) ring) = HashWords a8 a7 a6 a5 e8 e7 e6 e5).
  { rewrite eight_words_of_ring by lia. subst constants.
    rewrite (one_round first_round a b c d e f g h _ _ e1 a1) by (assumption || lia).
    rewrite (one_round (first_round + 1) a1 a b c e1 e f g _ _ e2 a2) by (assumption || lia).
    replace (first_round + 1 + 1) with (first_round + 2) by lia.
    rewrite (one_round (first_round + 2) a2 a1 a b e2 e1 e f _ _ e3 a3) by (assumption || lia).
    replace (first_round + 2 + 1) with (first_round + 3) by lia.
    rewrite (one_round (first_round + 3) a3 a2 a1 a e3 e2 e1 e _ _ e4 a4) by (assumption || lia).
    replace (first_round + 3 + 1) with (first_round + 4) by lia.
    rewrite (one_round (first_round + 4) a4 a3 a2 a1 e4 e3 e2 e1 _ _ e5 a5) by (assumption || lia).
    replace (first_round + 4 + 1) with (first_round + 5) by lia.
    rewrite (one_round (first_round + 5) a5 a4 a3 a2 e5 e4 e3 e2 _ _ e6 a6) by (assumption || lia).
    replace (first_round + 5 + 1) with (first_round + 6) by lia.
    rewrite (one_round (first_round + 6) a6 a5 a4 a3 e6 e5 e4 e3 _ _ e7 a7) by (assumption || lia).
    replace (first_round + 6 + 1) with (first_round + 7) by lia.
    rewrite (one_round (first_round + 7) a7 a6 a5 a4 e7 e6 e5 e4 _ _ e8 a8) by (assumption || lia).
    apply rounds_from_nil. }
  subst constants. clear - SH SH0 eight_rounds_are.
  do 8 forward.
  entailer!. rewrite eight_rounds_are. unfold constants_in_memory. cancel.
Qed.
