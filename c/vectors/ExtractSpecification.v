(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The specification that the proofs of the C rest on, turned into a program: check_vectors.ml runs it on test vectors.
   This is a test, by compiled code: no theorem rests on it. Natural numbers become machine integers, large enough for
   lengths and bytes; the integers of the hashes stay those of Rocq. *)

From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlNatInt.
From ShrincsProofsC Require Import SpecificationVerify.

Extraction Language OCaml.
Extraction "specification.ml" shrincs_verify.
