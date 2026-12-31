(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The promise of the path without state (src/verify.h): a signature of 5,777 bytes is accepted exactly when the root it
   leads to is that of the public key, as in slh_dsa_verify of the BIP. *)

Require Import VST.floyd.proofauto.
From ShrincsC Require Import library.
From ShrincsProofsC Require Export ProgramLibrary Memory.
From ShrincsProofsC Require Import SpecificationSha256 SpecificationHashes SpecificationStateless SpecificationVerify
  ProgramSha256 ProgramStandardLibrary ProgramStream ProgramTweakable ProgramMessageDigest ProgramSignature ProgramVerify
  ProgramFors ProgramHypertree ProgramStatelessDigest ProgramStatelessSignature.
Local Open Scope Z_scope.

(* The parts of a signature without state, after its first byte and its randomizer. *)
Definition fors_signature_of (signature : list byte) : list byte := sublist 17 2257 signature.
Definition layers_of (signature : list byte) : list byte := sublist 2257 5777 signature.

(* The FORS key that the digest chooses, on the first layer. *)
Definition chosen_key (public_key signature digest : list byte) : fors_key := {|
  key_layer := 0;
  key_tree := tree_index_of digest;
  key_pair := key_pair_of digest;
  key_seed := seed_of public_key;
  key_digest := fors_part digest;
  key_signature := fors_signature_of signature |}.

(* The root that a signature leads to. *)
Definition root_reached (public_key signature digest : list byte) : list byte :=
  hypertree_root_bytes (seed_of public_key) (layers_of signature) (fors_public_key (chosen_key public_key signature digest))
    (tree_index_of digest) (key_pair_of digest).

Definition stateless_signature_is_valid (public_key signature bound : list byte) : bool :=
  let digest :=
    stateless_digest_bytes (randomizer_of signature) (seed_of public_key) (stateless_root_of public_key) bound in
  same_bytes (byte_values (root_reached public_key signature digest)) (byte_values (stateless_root_of public_key)).

(* The root of the other path is in the public key too: the bound message holds it. *)
Definition verify_stateless_spec : ident * funspec :=
  DECLARE _shrincs_verify_stateless
  WITH hashes : val, view : val, bound : val, public_key_pointer : val, signature_pointer : val, view_share : share,
       signature_share : share, key_share : share, public_key : list byte, signature : list byte,
       context : message_part, message : message_part, gv : globals
  PRE [ tptr t_tweakable_hash, tptr t_stateless_signature, tptr t_bound_message, tptr tuchar ]
    PROP (readable_share view_share; readable_share signature_share; readable_share key_share;
          readable_share (part_share context); readable_share (part_share message); Zlength public_key = 48;
          Zlength signature = 5777; Zlength (part_bytes context) <= 255; Zlength (part_bytes message) <= 2 ^ 61 - 384)
    PARAMS (hashes; view; bound; public_key_pointer)
    GLOBALS (gv)
    SEP (hashes_at Tsh (seed_of public_key) hashes; stateless_view_at view_share signature_pointer view;
         bytes_at signature_share signature signature_pointer;
         bytes_at key_share (seed_of public_key) public_key_pointer;
         bytes_at key_share (stateless_root_of public_key) (offset_val 16 public_key_pointer);
         bound_message_at Tsh (Zlength (part_bytes context))
           [context; (offset_val 32 public_key_pointer, key_share, stateful_root_of public_key); message] bound;
         constants_in_memory gv; initial_state_in_memory gv; stateless_zeros_in_memory gv)
  POST [ tint ]
    EX status : int,
    PROP (status = Int.zero <->
          stateless_signature_is_valid public_key signature
            (bound_to context (offset_val 32 public_key_pointer, key_share, stateful_root_of public_key) message) = true)
    RETURN (Vint status)
    SEP (hashes_at Tsh (seed_of public_key) hashes; stateless_view_at view_share signature_pointer view;
         bytes_at signature_share signature signature_pointer;
         bytes_at key_share (seed_of public_key) public_key_pointer;
         bytes_at key_share (stateless_root_of public_key) (offset_val 16 public_key_pointer);
         bound_message_at Tsh (Zlength (part_bytes context))
           [context; (offset_val 32 public_key_pointer, key_share, stateful_root_of public_key); message] bound;
         constants_in_memory gv; initial_state_in_memory gv; stateless_zeros_in_memory gv).

Definition verify_stateless_promises : funspecs := [verify_stateless_spec].

(* The function proved. *)
Definition verify_stateless_functions : list (ident * Clight.fundef) :=
  [(_shrincs_verify_stateless, Internal f_shrincs_verify_stateless)].

Definition Gprog : funspecs :=
  verify_stateless_promises ++ hypertree_promises ++ fors_promises ++ stateless_digest_promises
  ++ message_digest_promises ++ tweakable_promises ++ stream_promises ++ standard_library.
