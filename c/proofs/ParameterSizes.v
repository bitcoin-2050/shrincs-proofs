(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* A parameter of one or two bytes. The caller may leave anything above it in its register: CompCert then starts the
   function by cutting the parameter to its size. It does so for Linux on 64-bit ARM; for macOS, where the caller has
   done it, it adds nothing. A proof that calls this tactic first holds for both texts. *)

Require Import VST.floyd.proofauto.

(* The parameter is in its range: cutting it leaves it as it is. *)
Ltac parameter_cut_to_its_size :=
  lazymatch goal with
  | |- semax _ _ (Ssequence (Sset ?parameter (Ecast (Etempvar ?parameter ?type) ?type)) _) _ =>
      forward; rewrite zero_ext_inrange by (simpl; rewrite Int.unsigned_repr by rep_lia; rep_lia)
  | |- _ => idtac
  end.
