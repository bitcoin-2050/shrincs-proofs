(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The steps of Ends.v are those of CompCert, when what is outside the program does what CompCert says of it.

   CompCert leaves open what an external function and assembly code do, with two parameters: every theorem that names
   its steps rests on them. Two axioms say what it asks of both. That is why the theorems about the end are not said with
   `Clight.step`: only the theorem of this file and the one of CompCertEnds.v rest on these names. *)

From Stdlib Require Import List.
From compcert Require Import Coqlib Maps Values AST Memory Events Globalenvs Ctypes Cop Clight.
From ShrincsProofsC Require Import Ends.

Definition as_compcert_says (ge : genv) : behaviour :=
  fun called arguments before answer after => exists trace, external_call called ge arguments before trace answer after.

Theorem compcert_steps_are_these : forall ge now next,
  (exists trace, step2 ge now trace next) <-> step_where (as_compcert_says ge) ge now next.
Proof.
  intros ge now next. split.
  - intros [trace step]. destruct step; econstructor; (eassumption || (eexists; eassumption)).
  - intros step. destruct step; try (match goal with says : as_compcert_says _ _ _ _ _ _ |- _ => destruct says as [trace says] end);
      eexists; econstructor; eassumption.
Qed.

Lemma compcert_makes_no_array_grow : forall ge, makes_no_array_grow (as_compcert_says ge).
Proof.
  intros ge called arguments before answer after [trace says] block valid. split.
  - eapply external_call_valid_block; eassumption.
  - intros offset kind permitted. eapply external_call_max_perm; eassumption.
Qed.
