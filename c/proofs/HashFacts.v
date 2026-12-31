(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* What the proofs of an incremental SHA-256 need from the specification: a message is hashed block after block,
   and the bytes after the last whole block wait. *)

Require Import VST.floyd.proofauto.
From ShrincsProofsC Require Import Bytes SpecificationSha256.
Local Open Scope Z_scope.

Lemma byte_values_app : forall first rest, byte_values (first ++ rest) = byte_values first ++ byte_values rest.
Proof. intros. apply map_app. Qed.

Lemma byte_values_length : forall bytes, length (byte_values bytes) = length bytes.
Proof. intros. apply length_map. Qed.

(* Cutting two lists into pieces, when the first is a whole number of pieces. *)
Lemma pieces_app : forall (element : Type) size count more (first rest : list element),
  length first = (size * count)%nat ->
  pieces size (first ++ rest) (count + more) = pieces size first count ++ pieces size rest more.
Proof.
  intros element size count. induction count as [| count induction_hypothesis]; intros more first rest whole.
  - replace first with (@nil element) by (symmetry; apply length_zero_iff_nil; lia). reflexivity.
  - cbn [pieces Nat.add app].
    rewrite List.firstn_app, List.skipn_app. replace (size - length first)%nat with 0%nat by lia.
    cbn [firstn skipn]. rewrite app_nil_r, induction_hypothesis; [reflexivity |].
    rewrite length_skipn. lia.
Qed.

(* Whole blocks first, then the rest. *)
Lemma hash_blocks_app : forall start first rest, Zlength first mod 64 = 0 ->
  hash_blocks start (byte_values (first ++ rest))
  = hash_blocks (hash_blocks start (byte_values first)) (byte_values rest).
Proof.
  intros start first rest whole. rewrite byte_values_app. unfold hash_blocks.
  rewrite length_app, !byte_values_length. rewrite Zlength_correct in whole.
  assert (blocks : length first = (64 * (length first / 64))%nat).
  { apply Nat2Z.inj. rewrite Nat2Z.inj_mul, Nat2Z.inj_div. change (Z.of_nat 64) with 64.
    pose proof (Z.div_mod (Z.of_nat (length first)) 64 ltac:(lia)). lia. }
  assert (count : ((length first + length rest) / 64 = length first / 64 + length rest / 64)%nat).
  { rewrite blocks at 1. rewrite Nat.add_comm, Nat.mul_comm, Nat.div_add by lia. lia. }
  rewrite count, pieces_app, fold_left_app by (rewrite byte_values_length; exact blocks). reflexivity.
Qed.

(* Less than a block changes nothing: it waits. *)
Lemma hash_blocks_short : forall start rest, Zlength rest < 64 -> hash_blocks start (byte_values rest) = start.
Proof.
  intros start rest short. unfold hash_blocks. rewrite byte_values_length. rewrite Zlength_correct in short.
  rewrite Nat.div_small by lia. reflexivity.
Qed.

(* The bytes after the last whole block play no part. *)
Lemma hash_blocks_whole_part : forall start first rest, Zlength first mod 64 = 0 -> Zlength rest < 64 ->
  hash_blocks start (byte_values (first ++ rest)) = hash_blocks start (byte_values first).
Proof. intros. rewrite hash_blocks_app, hash_blocks_short by assumption. reflexivity. Qed.
