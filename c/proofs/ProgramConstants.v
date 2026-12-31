(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The constants of the library that the promises of its functions speak of: the round constants and the initial state of
   SHA-256, and the four zeros that end H_msg_sl. *)

Require Import VST.floyd.proofauto.
From ShrincsC Require Import library.

(* The three constants, as the program declares them: written in the source, never changed afterwards. *)
Definition constant_variables : list (ident * globvar type) :=
  [(_SHRINCS_ROUND_CONSTANTS, v_SHRINCS_ROUND_CONSTANTS); (_SHRINCS_INITIAL_STATE, v_SHRINCS_INITIAL_STATE);
   (_mgf1_first_counter, v_mgf1_first_counter)].
