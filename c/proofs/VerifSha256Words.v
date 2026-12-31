(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The functions of one word of the portable SHA-256 compute those of section 4.1.2 of FIPS 180-4. *)

Require Import VST.floyd.proofauto.
From ShrincsC Require Import library.
From ShrincsProofsC Require Import SpecificationSha256 ProgramSha256.
Local Open Scope Z_scope.

Lemma body_rotate_right : semax_body Vprog Gprog f_shrincs_rotate_right rotate_right_spec.
Proof.
  start_function.
  forward.
  - entailer!. change (Int.unsigned Int.iwordsize) with 32. lia.
  - entailer!. f_equal. unfold rotate_right.
    symmetry. rewrite Int.or_commut. apply Int.or_ror.
    + unfold Int.ltu. rewrite Int.unsigned_repr, Int.unsigned_repr_wordsize by rep_lia.
      change Int.zwordsize with 32. rewrite zlt_true by lia. reflexivity.
    + unfold Int.ltu. rewrite Int.unsigned_repr, Int.unsigned_repr_wordsize by rep_lia.
      change Int.zwordsize with 32. rewrite zlt_true by lia. reflexivity.
    + rewrite add_repr. unfold Int.iwordsize. f_equal. change Int.zwordsize with 32. lia.
Qed.

Lemma body_choose : semax_body Vprog Gprog f_shrincs_choose choose_spec.
Proof. start_function. forward. Qed.

Lemma body_majority : semax_body Vprog Gprog f_shrincs_majority majority_spec.
Proof. start_function. forward. Qed.

Lemma body_big_sigma_zero : semax_body Vprog Gprog f_shrincs_big_sigma_zero big_sigma_zero_spec.
Proof.
  start_function.
  forward_call (x, 2). forward_call (x, 13). forward_call (x, 22). forward.
Qed.

Lemma body_big_sigma_one : semax_body Vprog Gprog f_shrincs_big_sigma_one big_sigma_one_spec.
Proof.
  start_function.
  forward_call (x, 6). forward_call (x, 11). forward_call (x, 25). forward.
Qed.

Lemma body_small_sigma_zero : semax_body Vprog Gprog f_shrincs_small_sigma_zero small_sigma_zero_spec.
Proof.
  start_function.
  forward_call (x, 7). forward_call (x, 18). forward.
Qed.

Lemma body_small_sigma_one : semax_body Vprog Gprog f_shrincs_small_sigma_one small_sigma_one_spec.
Proof.
  start_function.
  forward_call (x, 17). forward_call (x, 19). forward.
Qed.

Lemma body_temporary_one : semax_body Vprog Gprog f_shrincs_temporary_one temporary_one_spec.
Proof.
  start_function.
  forward_call e. forward_call (e, f, g). forward.
Qed.

Lemma body_temporary_two : semax_body Vprog Gprog f_shrincs_temporary_two temporary_two_spec.
Proof.
  start_function.
  forward_call x. forward_call (x, y, z). forward.
Qed.

Lemma body_next_word : semax_body Vprog Gprog f_shrincs_next_word next_word_spec.
Proof.
  start_function.
  forward_call two_back. forward_call fifteen_back. forward.
Qed.
