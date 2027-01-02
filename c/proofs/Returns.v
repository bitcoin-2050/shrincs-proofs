(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* A call of `shrincs_verify` returns.

   A run that is never without end is `EndsVerify`. A run that is never stuck is a hypothesis here: the soundness of VST
   is meant to give it, and that link is not proved in this repository. What a function from outside does is a parameter
   of the theorem, not an axiom: it holds for any, as long as it makes no array grow. *)

From Stdlib Require Import List Relation_Operators Operators_Properties.
From compcert Require Import Coqlib Maps Values AST Memory Globalenvs Ctypes Cop Clight Clightdefs.
From ShrincsC Require Import library.
From ShrincsProofsC Require Import Ends EndsRules EndsChecker EndsBounds EndsVerify.

Lemma steps_allowed : forall (outside allowed : behaviour) ge now next,
  (forall called arguments before answer after, outside called arguments before answer after ->
    allowed called arguments before answer after) ->
  step_where outside ge now next -> step_where allowed ge now next.
Proof. intros outside allowed ge now next weaker step. destruct step; econstructor; eauto. Qed.

Lemma comes_back_unless_stuck : forall outside ge k now, makes_no_array_grow outside ->
  comes_to ge (has_returned k) now -> never_stuck outside ge k now -> always_returns outside ge k now.
Proof.
  intros outside ge k now no_growth comes. induction comes as [now back | now _ hypothesis]; intros goes; [apply returned; exact back |].
  destruct (goes now (rt_refl _ _ _)) as [back | another]; [apply returned; exact back |].
  apply goes_on; [exact another |]. intros next step. apply hypothesis.
  - eapply steps_allowed; [exact no_growth | exact step].
  - intros later run. apply goes. eapply rt_trans; [apply rt_step; exact step | exact run].
Qed.

Theorem shrincs_verify_returns_anywhere : forall outside ge k arguments memory,
  holds_the_library ge -> makes_no_array_grow outside -> is_call_cont k ->
  never_stuck outside ge k (Callstate (Internal f_shrincs_verify) arguments k memory) ->
  always_returns outside ge k (Callstate (Internal f_shrincs_verify) arguments k memory).
Proof.
  intros outside ge k arguments memory library no_growth call_end goes.
  apply comes_back_unless_stuck; [exact no_growth | | exact goes].
  apply (shrincs_verify_ends_anywhere ge library); [exact call_end | exact I |].
  intros answer last _ _. apply comes_now. exists answer, last. reflexivity.
Qed.

Theorem shrincs_verify_returns : forall outside arguments memory,
  makes_no_array_grow outside ->
  never_stuck outside (globalenv prog) Kstop (Callstate (Internal f_shrincs_verify) arguments Kstop memory) ->
  always_returns outside (globalenv prog) Kstop (Callstate (Internal f_shrincs_verify) arguments Kstop memory).
Proof.
  intros outside arguments memory no_growth goes.
  apply shrincs_verify_returns_anywhere; [exact library_holds_itself | exact no_growth | exact I | exact goes].
Qed.
