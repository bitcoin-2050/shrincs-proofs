(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The specification of base_2b, written in Rocq line for line as in Lean
   (ShrincsProofs/Spec/Base2b.lean): natural numbers and lists only. Its equality with the Lean
   definition is not proved yet: c/import reads that definition in Rocq, and ASSUMPTIONS.md says what
   is left to believe meanwhile. Then the facts the proof of the C needs. *)

From Stdlib Require Import List Arith Lia.
Import ListNotations.

Definition bits_per_byte : nat := 8.

Fixpoint byte_at (bytes : list nat) (index : nat) : nat :=
  match bytes, index with
  | [], _ => 0
  | byte :: _, 0 => byte
  | _ :: rest, S index => byte_at rest index
  end.

Definition bit_at (bytes : list nat) (position : nat) : nat :=
  byte_at bytes (position / bits_per_byte) / 2 ^ (bits_per_byte - 1 - position mod bits_per_byte) mod 2.

Definition bits_value (bytes : list nat) (start width : nat) : nat :=
  fold_left (fun value offset => 2 * value + bit_at bytes (start + offset)) (seq 0 width) 0.

Definition base2b (bytes : list nat) (b out_len : nat) : list nat :=
  map (fun index => bits_value bytes (index * b) b) (seq 0 out_len).

(* ---- Facts ---- *)

(* The byte at `index` is the standard lookup, zero past the end. *)
Lemma byte_at_nth_error : forall bytes index,
  byte_at bytes index = match nth_error bytes index with Some byte => byte | None => 0 end.
Proof.
  intros bytes. induction bytes as [| byte rest induction_hypothesis]; intros index.
  - destruct index; reflexivity.
  - destruct index; [reflexivity | apply induction_hypothesis].
Qed.

Definition bits_fold (bytes : list nat) (start initial width : nat) : nat :=
  fold_left (fun value offset => 2 * value + bit_at bytes (start + offset)) (seq 0 width) initial.

Lemma bit_at_le_one : forall bytes position, bit_at bytes position <= 1.
Proof.
  intros bytes position. unfold bit_at.
  pose proof (Nat.mod_upper_bound
    (byte_at bytes (position / bits_per_byte) / 2 ^ (bits_per_byte - 1 - position mod bits_per_byte)) 2).
  lia.
Qed.

Lemma bits_fold_succ : forall bytes start initial width,
  bits_fold bytes start initial (S width)
  = 2 * bits_fold bytes start initial width + bit_at bytes (start + width).
Proof.
  intros. unfold bits_fold. rewrite seq_S, fold_left_app. reflexivity.
Qed.

Lemma bits_fold_initial : forall bytes start initial width,
  bits_fold bytes start initial width = initial * 2 ^ width + bits_fold bytes start 0 width.
Proof.
  intros bytes start initial width. induction width as [| width induction_hypothesis].
  - unfold bits_fold. simpl. lia.
  - rewrite !bits_fold_succ, induction_hypothesis. rewrite Nat.pow_succ_r'. lia.
Qed.

Lemma bits_value_lt : forall bytes start width, bits_value bytes start width < 2 ^ width.
Proof.
  intros bytes start width. change (bits_value bytes start width) with (bits_fold bytes start 0 width).
  induction width as [| width induction_hypothesis].
  - unfold bits_fold. simpl. lia.
  - rewrite bits_fold_succ, Nat.pow_succ_r'. pose proof (bit_at_le_one bytes (start + width)). lia.
Qed.

Lemma bits_value_add : forall bytes start first second,
  bits_value bytes start (first + second)
  = bits_value bytes start first * 2 ^ second + bits_value bytes (start + first) second.
Proof.
  intros bytes start first second.
  change (bits_value bytes start (first + second)) with (bits_fold bytes start 0 (first + second)).
  change (bits_value bytes start first) with (bits_fold bytes start 0 first).
  change (bits_value bytes (start + first) second) with (bits_fold bytes (start + first) 0 second).
  induction second as [| second induction_hypothesis].
  - rewrite Nat.add_0_r. unfold bits_fold at 3. simpl. lia.
  - replace (first + S second) with (S (first + second)) by lia.
    rewrite !bits_fold_succ, induction_hypothesis, Nat.pow_succ_r'.
    replace (start + (first + second)) with (start + first + second) by lia. lia.
Qed.

(* A byte is its eight bits, most significant first; computed on all 256 bytes. *)
Lemma byte_from_bits : forall byte, byte < 256 ->
  2 * (2 * (2 * (2 * (2 * (2 * (2 * (2 * 0 + byte / 128 mod 2) + byte / 64 mod 2) + byte / 32 mod 2)
    + byte / 16 mod 2) + byte / 8 mod 2) + byte / 4 mod 2) + byte / 2 mod 2) + byte / 1 mod 2 = byte.
Proof.
  intros byte byte_bound.
  assert (all_bytes : forallb (fun candidate =>
    Nat.eqb (2 * (2 * (2 * (2 * (2 * (2 * (2 * (2 * 0 + candidate / 128 mod 2) + candidate / 64 mod 2)
      + candidate / 32 mod 2) + candidate / 16 mod 2) + candidate / 8 mod 2) + candidate / 4 mod 2)
      + candidate / 2 mod 2) + candidate / 1 mod 2) candidate) (seq 0 256) = true)
    by (vm_compute; reflexivity).
  rewrite forallb_forall in all_bytes.
  apply Nat.eqb_eq, all_bytes, in_seq. lia.
Qed.

Lemma bits_value_byte : forall bytes, Forall (fun byte => byte < 256) bytes ->
  forall index, bits_value bytes (8 * index) 8 = byte_at bytes index.
Proof.
  intros bytes all_bytes index.
  assert (position_byte : forall offset, offset < 8 -> (8 * index + offset) / 8 = index).
  { intros offset offset_bound. rewrite Nat.mul_comm, Nat.div_add_l by lia.
    rewrite Nat.div_small by lia. lia. }
  assert (position_bit : forall offset, offset < 8 -> (8 * index + offset) mod 8 = offset).
  { intros offset offset_bound. rewrite Nat.mul_comm, Nat.add_comm, Nat.Div0.mod_add.
    apply Nat.mod_small. lia. }
  assert (byte_bound : byte_at bytes index < 256).
  { rewrite byte_at_nth_error. destruct (nth_error bytes index) as [byte |] eqn:lookup; [| lia].
    apply nth_error_In in lookup. rewrite Forall_forall in all_bytes. apply all_bytes, lookup. }
  unfold bits_value, bit_at, bits_per_byte. cbn [seq fold_left].
  rewrite !position_byte, !position_bit by lia.
  cbn -[Nat.div Nat.modulo Nat.mul Nat.add byte_at].
  apply byte_from_bits, byte_bound.
Qed.

Lemma base2b_succ : forall bytes b count,
  base2b bytes b (S count) = base2b bytes b count ++ [bits_value bytes (count * b) b].
Proof.
  intros. unfold base2b. rewrite seq_S, map_app. reflexivity.
Qed.

Lemma base2b_length : forall bytes b count, length (base2b bytes b count) = count.
Proof.
  intros. unfold base2b. rewrite length_map, length_seq. reflexivity.
Qed.
