(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* No run of a call of `shrincs_verify` is without end, said with the steps of CompCert alone: nothing of Ends.v is left
   to read. *)

From compcert Require Import Memory Globalenvs Ctypes Clight Clightdefs.
From ShrincsC Require Import library.
From ShrincsProofsC Require Import Ends EndsVerify Returns CompCertSteps.

(* `Acc` is Rocq's own word for a state from which every run is finite. *)
Theorem no_infinite_run_in_compcert : forall memory arguments,
  Acc (fun next now => exists trace, step2 (globalenv prog) now trace next)
    (Callstate (Internal f_shrincs_verify) arguments Kstop memory).
Proof.
  intros memory arguments.
  induction (shrincs_verify_ends memory arguments) as [now _ every_next_ends].
  constructor. intros next step.
  apply every_next_ends.
  apply compcert_steps_are_these in step.
  eapply steps_allowed; [exact (compcert_makes_no_array_grow (globalenv prog)) | exact step].
Qed.
