(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The promise of the cut of a signature without state (src/signature.h): 5,776 bytes after the first one, read in
   order. *)

Require Import VST.floyd.proofauto.
From ShrincsC Require Import library.
From ShrincsProofsC Require Export ProgramLibrary Memory.
From ShrincsProofsC Require Import ProgramFors ProgramHypertree.
Local Open Scope Z_scope.

(* The view of a signature without state: the randomizer at byte 1, the ten FORS trees from byte 17, the five layers
   of the hypertree from byte 2257. *)
Definition stateless_view_at (view_share : share) (signature_pointer view : val) : mpred :=
  (field_at view_share t_stateless_signature (DOT _randomizer) (offset_val 1 signature_pointer) view
  * field_at view_share t_stateless_signature (DOT _fors_trees) (fors_pointers (offset_val 17 signature_pointer)) view
  * field_at view_share t_stateless_signature (DOT _layers) (layer_pointers (offset_val 2257 signature_pointer)) view)%logic.

Definition decode_stateless_spec : ident * funspec :=
  DECLARE _shrincs_decode_stateless
  WITH view : val, signature_pointer : val, view_share : share
  PRE [ tptr t_stateless_signature, tptr tuchar ]
    PROP (writable_share view_share; isptr signature_pointer)
    PARAMS (view; offset_val 1 signature_pointer)
    SEP (data_at_ view_share t_stateless_signature view)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (stateless_view_at view_share signature_pointer view).

Definition stateless_signature_promises : funspecs := [decode_stateless_spec].

(* The function proved. *)
Definition stateless_signature_functions : list (ident * Clight.fundef) :=
  [(_shrincs_decode_stateless, Internal f_shrincs_decode_stateless)].

Definition Gprog : funspecs := stateless_signature_promises.
