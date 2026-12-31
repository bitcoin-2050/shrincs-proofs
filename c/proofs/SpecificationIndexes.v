(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The WOTS-TW message map and the WOTS+C constant sum, written in Rocq line for line as in Lean
   (ShrincsProofs/Spec/Indexes.lean): natural numbers and lists only. Then the facts the proofs of
   the C need. *)

From Stdlib Require Import List Arith Lia.
From ShrincsProofsC Require Import SpecificationBase2b.
Import ListNotations.

Definition chain_bits : nat := 4.
Definition wots_tw_message_chains : nat := 32.
Definition wots_tw_checksum_chains : nat := 3.
Definition wots_tw_checksum_max : nat := 480.
Definition wots_c_chains : nat := 32.
Definition wots_c_constant_sum : nat := 240.

Definition index_sum (indexes : list nat) : nat :=
  fold_left (fun total index => total + index) indexes 0.

Definition wots_tw_message_to_indexes (message : list nat) : list nat :=
  let message_indexes := base2b message chain_bits wots_tw_message_chains in
  let checksum := wots_tw_checksum_max - index_sum message_indexes in
  message_indexes ++ map (fun shift_index => checksum / 2 ^ (chain_bits * shift_index) mod 2 ^ chain_bits)
    (rev (seq 0 wots_tw_checksum_chains)).

Definition wots_c_constant_sum_indexes (grind_hash : list nat) : option (list nat) :=
  let indexes := base2b grind_hash chain_bits wots_c_chains in
  if Nat.eqb (index_sum indexes) wots_c_constant_sum then Some indexes else None.

(* Whether the grinding hash gives a constant-sum index set. *)
Definition constant_sum_found (grind_hash : list nat) : bool :=
  match wots_c_constant_sum_indexes grind_hash with Some _ => true | None => false end.

(* The worked example of BIP 363 ("WOTS-TW", "Example"): the checksum 260 is appended as 1, 0, 4. *)
Example worked_example :
  wots_tw_message_to_indexes [171; 34; 60; 248; 18; 130; 42; 157; 171; 34; 60; 248; 18; 130; 42; 157]
  = [10; 11; 2; 2; 3; 12; 15; 8; 1; 2; 8; 2; 2; 10; 9; 13;
     10; 11; 2; 2; 3; 12; 15; 8; 1; 2; 8; 2; 2; 10; 9; 13; 1; 0; 4].
Proof. vm_compute. reflexivity. Qed.

(* ---- Facts ---- *)

Lemma index_sum_app : forall indexes index,
  index_sum (indexes ++ [index]) = index_sum indexes + index.
Proof. intros. unfold index_sum. rewrite fold_left_app. reflexivity. Qed.

Lemma base2b_bound : forall bytes bits count value, In value (base2b bytes bits count) -> value < 2 ^ bits.
Proof.
  intros bytes bits count value member. unfold base2b in member.
  apply in_map_iff in member. destruct member as [index [is_value _]]. subst value.
  apply bits_value_lt.
Qed.

Lemma index_sum_firstn_bound : forall indexes count,
  (forall index, In index indexes -> index < 16) -> index_sum (firstn count indexes) <= 15 * count.
Proof.
  intros indexes count small. revert indexes small. induction count as [| count induction_hypothesis].
  - intros. reflexivity.
  - intros indexes small. destruct indexes as [| first rest]; [unfold index_sum; simpl; lia |].
    simpl firstn. unfold index_sum. simpl.
    assert (shifted : forall start values, fold_left (fun total index => total + index) values start
      = start + fold_left (fun total index => total + index) values 0).
    { intros start values. revert start. induction values as [| value values sub]; intros start.
      - simpl. lia.
      - simpl. rewrite (sub (start + value)), (sub value). lia. }
    rewrite shifted. fold (index_sum (firstn count rest)).
    pose proof (small first (or_introl eq_refl)).
    pose proof (induction_hypothesis rest (fun index member => small index (or_intror member))). lia.
Qed.
