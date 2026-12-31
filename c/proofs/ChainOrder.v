(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The order in which many chains walk together, longest first, apart from any code: which chains still walk at a
   step are the first ones of the order, and their count is known before the walk. *)

Require Import VST.floyd.proofauto.
Local Open Scope Z_scope.

(* The numbers from 0 to `count`, without it. *)
Definition upto (count : Z) : list Z := map Z.of_nat (seq 0 (Z.to_nat count)).

Lemma upto_length : forall count, 0 <= count -> Zlength (upto count) = count.
Proof. intros. unfold upto. rewrite Zlength_correct, length_map, length_seq. lia. Qed.

Lemma upto_next : forall count, 0 <= count -> upto (count + 1) = upto count ++ [count].
Proof.
  intros count nonnegative. unfold upto. rewrite Z2Nat.inj_add by lia.
  replace (Z.to_nat count + Z.to_nat 1)%nat with (S (Z.to_nat count)) by lia.
  rewrite seq_S, map_app. simpl. rewrite Z2Nat.id by lia. reflexivity.
Qed.

Lemma in_upto : forall count number, In number (upto count) <-> 0 <= number < count.
Proof.
  intros. unfold upto. rewrite in_map_iff. split.
  - intros (place & is_number & inside). apply in_seq in inside. lia.
  - intros inside. exists (Z.to_nat number). rewrite in_seq. lia.
Qed.

Lemma Znth_upto : forall count number, 0 <= number < count -> Znth number (upto count) = number.
Proof.
  intros count number inside. unfold upto.
  rewrite Znth_map by (rewrite Zlength_correct, length_seq; lia).
  rewrite <- nth_Znth by (rewrite Zlength_correct, length_seq; lia). rewrite seq_nth by lia. lia.
Qed.

(* No chain makes more than 15 steps. *)
Definition few_steps (chains : Z) (steps : Z -> Z) : Prop := forall chain, 0 <= chain < chains -> 0 <= steps chain <= 15.

(* The chains below `limit` that make exactly `count` steps. *)
Definition chains_with (steps : Z -> Z) (limit count : Z) : list Z :=
  filter (fun chain => steps chain =? count) (upto limit).

(* The chains that make more than `15 - kinds` steps, longest first, ties in the order of the chains. *)
Fixpoint longest_first (chains : Z) (steps : Z -> Z) (kinds : nat) : list Z :=
  match kinds with
  | O => []
  | S others => longest_first chains steps others ++ chains_with steps chains (15 - Z.of_nat others)
  end.

Definition walking_order (chains : Z) (steps : Z -> Z) : list Z := longest_first chains steps 16.

(* How many chains below `limit` make more than `step` steps: those that still walk at this step. *)
Definition walking_count (steps : Z -> Z) (limit step : Z) : Z :=
  Zlength (filter (fun chain => step <? steps chain) (upto limit)).

Lemma filter_next : forall (test : Z -> bool) limit, 0 <= limit ->
  filter test (upto (limit + 1)) = filter test (upto limit) ++ (if test limit then [limit] else []).
Proof. intros. rewrite upto_next by assumption. rewrite filter_app. reflexivity. Qed.

Lemma in_longest_first : forall chains steps, few_steps chains steps -> forall kinds chain, (kinds <= 16)%nat ->
  In chain (longest_first chains steps kinds) <-> 0 <= chain < chains /\ 15 - Z.of_nat kinds < steps chain.
Proof.
  intros chains steps few. induction kinds as [| kinds induction_hypothesis]; intros chain small.
  - simpl. split; [contradiction |]. intros [inside more]. specialize (few chain inside). lia.
  - cbn [longest_first]. rewrite in_app_iff, induction_hypothesis by lia. unfold chains_with.
    rewrite filter_In, in_upto, Z.eqb_eq. lia.
Qed.

Lemma count_split : forall (steps : Z -> Z) numbers least,
  Zlength (filter (fun chain => least - 1 <? steps chain) numbers)
  = Zlength (filter (fun chain => least <? steps chain) numbers)
    + Zlength (filter (fun chain => steps chain =? least) numbers).
Proof.
  intros steps numbers least. induction numbers as [| number others induction_hypothesis]; [reflexivity |].
  cbn [filter].
  destruct (Z.ltb_spec (least - 1) (steps number)), (Z.ltb_spec least (steps number)), (Z.eqb_spec (steps number) least);
    rewrite ?Zlength_cons; lia.
Qed.

Lemma longest_first_length : forall chains steps, few_steps chains steps -> forall kinds, (kinds <= 16)%nat ->
  Zlength (longest_first chains steps kinds) = walking_count steps chains (15 - Z.of_nat kinds).
Proof.
  intros chains steps few. induction kinds as [| kinds induction_hypothesis]; intros small.
  - unfold walking_count.
    assert (nobody : filter (fun chain => 15 - Z.of_nat 0 <? steps chain) (upto chains) = []).
    { destruct (filter _ (upto chains)) as [| chain others] eqn: found; [reflexivity |].
      assert (member : In chain (chain :: others)) by (left; reflexivity).
      rewrite <- found, filter_In, in_upto, Z.ltb_lt in member. destruct member as [inside more].
      specialize (few chain inside). lia. }
    rewrite nobody. reflexivity.
  - cbn [longest_first]. rewrite Zlength_app, induction_hypothesis by lia. unfold walking_count, chains_with.
    rewrite <- count_split. do 2 f_equal. extensionality chain. f_equal. lia.
Qed.

Lemma walking_count_is_a_length : forall chains steps, few_steps chains steps -> forall step, 0 <= step <= 15 ->
  walking_count steps chains step = Zlength (longest_first chains steps (Z.to_nat (15 - step))).
Proof. intros chains steps few step small. rewrite (longest_first_length chains steps few) by lia. f_equal. lia. Qed.

(* The order starts with those that make more steps. *)
Lemma longest_first_prefix : forall chains steps kinds, (kinds <= 16)%nat ->
  exists others, walking_order chains steps = longest_first chains steps kinds ++ others /\
    forall chain, In chain others -> steps chain <= 15 - Z.of_nat kinds.
Proof.
  intros chains steps kinds small. unfold walking_order. remember (16 - kinds)%nat as missing eqn: missing_is.
  revert kinds small missing_is. induction missing as [| missing induction_hypothesis]; intros kinds small missing_is.
  - replace kinds with 16%nat by lia. exists []. rewrite app_nil_r. split; [reflexivity | contradiction].
  - destruct (induction_hypothesis (S kinds) ltac:(lia) ltac:(lia)) as (others & cut & shorter).
    exists (chains_with steps chains (15 - Z.of_nat kinds) ++ others). split.
    + rewrite cut. cbn [longest_first]. rewrite <- app_assoc. reflexivity.
    + intros chain member. apply in_app_iff in member. destruct member as [exactly | other].
      * unfold chains_with in exactly. rewrite filter_In, Z.eqb_eq in exactly. lia.
      * specialize (shorter chain other). lia.
Qed.

(* The first `walking_count step` places hold the chains that walk at `step`, and no others. *)
Lemma walks_iff : forall chains steps, few_steps chains steps -> forall step slot, 0 <= step <= 15 ->
  0 <= slot < Zlength (walking_order chains steps) ->
  slot < walking_count steps chains step <-> step < steps (Znth slot (walking_order chains steps)).
Proof.
  intros chains steps few step slot small inside. rewrite (walking_count_is_a_length chains steps few) by lia.
  destruct (longest_first_prefix chains steps (Z.to_nat (15 - step)) ltac:(lia)) as (others & cut & shorter).
  rewrite cut in inside |- *. rewrite Zlength_app in inside.
  destruct (Z_lt_dec slot (Zlength (longest_first chains steps (Z.to_nat (15 - step))))) as [first | not_first].
  - rewrite Znth_app1 by lia. split; [intros _ | intros _; exact first].
    assert (member : In (Znth slot (longest_first chains steps (Z.to_nat (15 - step)))) (longest_first chains steps (Z.to_nat (15 - step))))
      by (apply Znth_In; lia).
    apply (in_longest_first chains steps few) in member; lia.
  - rewrite Znth_app2 by lia. split; [lia |]. intros more.
    assert (member : In (Znth (slot - Zlength (longest_first chains steps (Z.to_nat (15 - step)))) others) others)
      by (apply Znth_In; lia).
    specialize (shorter _ member). lia.
Qed.

(* Nobody is left out, and nobody comes from elsewhere. *)
Lemma in_walking_order : forall chains steps, few_steps chains steps -> forall chain,
  In chain (walking_order chains steps) <-> 0 <= chain < chains.
Proof.
  intros chains steps few chain. unfold walking_order. rewrite (in_longest_first chains steps few) by lia. split; [tauto |].
  intros inside. specialize (few chain inside). lia.
Qed.

Lemma walking_order_inside : forall chains steps, few_steps chains steps -> forall slot,
  0 <= slot < Zlength (walking_order chains steps) -> 0 <= Znth slot (walking_order chains steps) < chains.
Proof. intros chains steps few slot inside. apply (in_walking_order chains steps few), Znth_In, inside. Qed.

Lemma walking_count_bound : forall steps limit step, 0 <= limit -> 0 <= walking_count steps limit step <= limit.
Proof.
  intros steps limit step nonnegative. unfold walking_count. split; [apply Zlength_nonneg |].
  rewrite <- (upto_length limit) at 2 by assumption. rewrite !Zlength_correct. apply inj_le, filter_length_le.
Qed.

Lemma walking_order_length : forall chains steps, 0 <= chains -> few_steps chains steps ->
  Zlength (walking_order chains steps) = chains.
Proof.
  intros chains steps some_chains few. unfold walking_order. rewrite (longest_first_length chains steps few) by lia. unfold walking_count.
  assert (everybody : filter (fun chain => 15 - Z.of_nat 16 <? steps chain) (upto chains) = upto chains).
  { apply forallb_filter_id, forallb_forall. intros chain member. apply in_upto in member.
    specialize (few chain member). apply Z.ltb_lt. lia. }
  rewrite everybody. apply upto_length. assumption.
Qed.

Lemma walking_count_next : forall steps limit step, 0 <= limit ->
  walking_count steps (limit + 1) step = walking_count steps limit step + (if step <? steps limit then 1 else 0).
Proof.
  intros. unfold walking_count. rewrite filter_next by assumption. rewrite Zlength_app.
  destruct (step <? steps limit); reflexivity.
Qed.

Lemma chains_with_next : forall steps limit count, 0 <= limit ->
  chains_with steps (limit + 1) count = chains_with steps limit count ++ (if steps limit =? count then [limit] else []).
Proof. intros steps limit count nonnegative. exact (filter_next (fun chain => steps chain =? count) limit nonnegative). Qed.

(* While the order is built, there is room for the next chain. *)
Lemma order_has_room : forall chains steps, 0 <= chains -> few_steps chains steps -> forall kinds chain,
  (kinds < 16)%nat -> 0 <= chain < chains -> steps chain = 15 - Z.of_nat kinds ->
  Zlength (longest_first chains steps kinds ++ chains_with steps chain (15 - Z.of_nat kinds)) < chains.
Proof.
  intros chains steps some_chains few kinds chain small inside same.
  assert (more : forall limit, chain + 1 <= limit ->
      Zlength (chains_with steps chain (15 - Z.of_nat kinds)) + 1
        <= Zlength (chains_with steps limit (15 - Z.of_nat kinds))).
  { intros limit further. replace limit with (chain + 1 + Z.of_nat (Z.to_nat (limit - (chain + 1)))) by lia.
    induction (Z.to_nat (limit - (chain + 1))) as [| further_by induction_hypothesis].
    - replace (chain + 1 + Z.of_nat 0) with (chain + 1) by lia.
      rewrite chains_with_next, same, Z.eqb_refl, Zlength_app by lia. rewrite Zlength_cons, Zlength_nil. lia.
    - replace (chain + 1 + Z.of_nat (S further_by)) with (chain + 1 + Z.of_nat further_by + 1) by lia.
      rewrite (chains_with_next steps (chain + 1 + Z.of_nat further_by)), Zlength_app by lia.
      pose proof (Zlength_nonneg (if steps (chain + 1 + Z.of_nat further_by) =? 15 - Z.of_nat kinds
        then [chain + 1 + Z.of_nat further_by] else [])). lia. }
  specialize (more chains ltac:(lia)).
  pose proof (longest_first_length chains steps few (S kinds) ltac:(lia)) as whole. cbn [longest_first] in whole.
  pose proof (walking_count_bound steps chains (15 - Z.of_nat (S kinds)) some_chains).
  rewrite Zlength_app in *. lia.
Qed.
