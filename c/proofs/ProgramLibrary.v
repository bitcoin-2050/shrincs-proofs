(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The library as clightgen (CompCert, INRIA) read it: one program for every proof, the types of its
   structures and its global variables. The logic is the one of VST. *)

Require Import VST.floyd.proofauto.
From ShrincsC Require Import library.
From ShrincsProofsC Require Export Bytes.

#[export] Instance CompSpecs : compspecs. make_compspecs prog. Defined.
Definition Vprog : varspecs. mk_varspecs prog. Defined.

Definition t_state := Tstruct _shrincs_sha256_state noattr.
Definition t_block := Tstruct _shrincs_block noattr.
Definition t_hash_value := Tstruct _shrincs_hash_value noattr.
Definition t_address := Tstruct _shrincs_address noattr.
