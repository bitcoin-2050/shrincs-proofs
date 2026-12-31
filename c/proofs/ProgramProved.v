(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* Every function of the library that is proved, with its promise, and the promises that are believed: those of
   the C standard library. *)

Require Import VST.floyd.proofauto.
From ShrincsProofsC Require Export ProgramLibrary.
From ShrincsProofsC Require Import ProgramIndexes ProgramSha256 ProgramStandardLibrary ProgramStream
  ProgramTweakable ProgramMessageDigest ProgramChains ProgramWotsC ProgramTrees ProgramSignature ProgramVerify
  ProgramStatelessAddresses ProgramFors ProgramWotsTw ProgramXmss ProgramHypertree ProgramStatelessDigest
  ProgramStatelessSignature ProgramVerifyStateless ProgramShrincsVerify.

Definition proved_promises : funspecs :=
  ProgramIndexes.Gprog ++ ProgramSha256.Gprog ++ stream_promises ++ tweakable_promises ++ message_digest_promises
  ++ chains_promises ++ wots_c_promises ++ trees_promises ++ signature_promises ++ verify_promises
  ++ stateless_addresses_promises ++ fors_promises ++ wots_tw_promises ++ xmss_promises ++ hypertree_promises
  ++ stateless_digest_promises ++ stateless_signature_promises ++ verify_stateless_promises ++ shrincs_verify_promises.

Definition proved_functions : list (ident * Clight.fundef) :=
  ProgramIndexes.proved_functions ++ ProgramSha256.proved_functions ++ stream_functions ++ tweakable_functions
  ++ message_digest_functions ++ chains_functions ++ wots_c_functions ++ trees_functions ++ signature_functions
  ++ verify_functions ++ stateless_addresses_functions ++ fors_functions ++ wots_tw_functions ++ xmss_functions
  ++ hypertree_functions ++ stateless_digest_functions ++ stateless_signature_functions ++ verify_stateless_functions
  ++ shrincs_verify_functions.

Definition every_promise : funspecs := proved_promises ++ standard_library.

(* What the proofs of WOTS+C count on. *)
Definition wots_c_counts_on : funspecs :=
  wots_c_promises ++ chains_promises ++ tweakable_promises ++ stream_promises ++ ProgramIndexes.Gprog
  ++ standard_library.

(* What the proofs of FORS count on. *)
Definition fors_counts_on : funspecs :=
  fors_promises ++ stateless_addresses_promises ++ tweakable_promises ++ stream_promises ++ ProgramIndexes.Gprog
  ++ standard_library.

(* What the proof of WOTS-TW counts on. *)
Definition wots_tw_counts_on : funspecs :=
  wots_tw_promises ++ stateless_addresses_promises ++ wots_c_promises ++ chains_promises ++ tweakable_promises
  ++ stream_promises ++ ProgramIndexes.Gprog ++ standard_library.
