(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The promises of the verification of a signature with state (src/verify.h), up to the whole of it: the library
   accepts exactly when shrincs_verify of the BIP does. *)

Require Import VST.floyd.proofauto.
From ShrincsC Require Import library.
From ShrincsProofsC Require Export ProgramLibrary Memory.
From ShrincsProofsC Require Import SpecificationSha256 SpecificationHashes SpecificationStateful SpecificationVerify
  ProgramSha256 ProgramStandardLibrary ProgramStream ProgramTweakable ProgramMessageDigest ProgramChains
  ProgramWotsC ProgramTrees ProgramSignature.
Local Open Scope Z_scope.

Definition t_signature_view := Tstruct _shrincs_signature_view noattr.
Definition t_verified := Tstruct _shrincs_verified noattr.

(* ---- The root of a signature ---- *)

(* The part of the signature that follows the leaf index. *)
Definition tree_part (signature : list byte) (height : Z) : list byte :=
  sublist (header_size height) (Zlength signature) signature.

Definition root_of (pk_seed signature : list byte) (height : Z) (digest : list byte) : option (list nat) :=
  fxmss_public_key_from_signature (leaf_index_of signature height) height (byte_values (tree_part signature height))
    (byte_values digest) (byte_values pk_seed).

Definition stateful_root_from_signature_spec : ident * funspec :=
  DECLARE _shrincs_stateful_root_from_signature
  WITH hashes : val, root : val, view : val, digest_pointer : val, signature_pointer : val, hashes_share : share,
       root_share : share, view_share : share, digest_share : share, signature_share : share, pk_seed : list byte,
       signature : list byte, height : Z, digest : list byte, gv : globals
  PRE [ tptr t_tweakable_hash, tptr tuchar, tptr t_stateful_signature, tptr tuchar ]
    PROP (writable_share hashes_share; writable_share root_share; readable_share view_share;
          readable_share digest_share; readable_share signature_share; 0 <= height < 255;
          well_formed signature height = true; Zlength digest = 32)
    PARAMS (hashes; root; view; digest_pointer)
    GLOBALS (gv)
    SEP (hashes_at hashes_share pk_seed hashes; data_at_ root_share (tarray tuchar 16) root;
         data_at view_share t_stateful_signature (view_of signature height signature_pointer) view;
         bytes_at digest_share digest digest_pointer; bytes_at signature_share signature signature_pointer;
         constants_in_memory gv)
  POST [ tint ]
    PROP ()
    RETURN (is_found (root_of pk_seed signature height digest))
    SEP (hashes_at hashes_share pk_seed hashes; found_at root_share (root_of pk_seed signature height digest) root;
         data_at view_share t_stateful_signature (view_of signature height signature_pointer) view;
         bytes_at digest_share digest digest_pointer; bytes_at signature_share signature signature_pointer;
         constants_in_memory gv).

(* ---- The path with state ---- *)

(* The three values of a public key, each 16 bytes. *)
Definition seed_of (public_key : list byte) : list byte := sublist 0 16 public_key.
Definition stateless_root_of (public_key : list byte) : list byte := sublist 16 32 public_key.
Definition stateful_root_of (public_key : list byte) : list byte := sublist 32 48 public_key.

(* What the message is bound to: its context, the root of the other path, then itself. *)
Definition bound_to (context root message : message_part) : list byte :=
  bound_bytes (Zlength (part_bytes context)) [context; root; message].

Definition stateful_signature_is_valid (public_key signature : list byte) (height : Z) (bound : list byte) : bool :=
  match root_of (seed_of public_key) signature height
    (stateful_digest_bytes (randomizer_of signature) (seed_of public_key) (stateful_root_of public_key) height
      (leaf_index_of signature height) bound) with
  | Some root => same_bytes root (byte_values (stateful_root_of public_key))
  | None => false
  end.

(* The root of the other path is in the public key too: the bound message holds it. *)
Definition verify_stateful_spec : ident * funspec :=
  DECLARE _shrincs_verify_stateful
  WITH hashes : val, view : val, bound : val, public_key_pointer : val, detail : val, signature_pointer : val,
       view_share : share, detail_share : share, signature_share : share, key_share : share,
       public_key : list byte, signature : list byte, height : Z, context : message_part, message : message_part,
       gv : globals
  PRE [ tptr t_tweakable_hash, tptr t_stateful_signature, tptr t_bound_message, tptr tuchar, tptr t_error_detail ]
    PROP (readable_share view_share; writable_share detail_share; readable_share signature_share;
          readable_share key_share; readable_share (part_share context); readable_share (part_share message);
          Zlength public_key = 48; 0 <= height < 255; well_formed signature height = true;
          Zlength (part_bytes context) <= 255; Zlength (part_bytes message) <= 2 ^ 61 - 384)
    PARAMS (hashes; view; bound; public_key_pointer; detail)
    GLOBALS (gv)
    SEP (hashes_at Tsh (seed_of public_key) hashes;
         data_at view_share t_stateful_signature (view_of signature height signature_pointer) view;
         bytes_at signature_share signature signature_pointer;
         bytes_at key_share (seed_of public_key) public_key_pointer;
         bytes_at key_share (stateful_root_of public_key) (offset_val 32 public_key_pointer);
         bound_message_at Tsh (Zlength (part_bytes context))
           [context; (offset_val 16 public_key_pointer, key_share, stateless_root_of public_key); message] bound;
         data_at_ detail_share t_error_detail detail; constants_in_memory gv; initial_state_in_memory gv)
  POST [ tint ]
    EX status : int,
    PROP (status = Int.zero <->
          stateful_signature_is_valid public_key signature height
            (bound_to context (offset_val 16 public_key_pointer, key_share, stateless_root_of public_key) message) = true)
    RETURN (Vint status)
    SEP (hashes_at Tsh (seed_of public_key) hashes;
         data_at view_share t_stateful_signature (view_of signature height signature_pointer) view;
         bytes_at signature_share signature signature_pointer;
         bytes_at key_share (seed_of public_key) public_key_pointer;
         bytes_at key_share (stateful_root_of public_key) (offset_val 32 public_key_pointer);
         bound_message_at Tsh (Zlength (part_bytes context))
           [context; (offset_val 16 public_key_pointer, key_share, stateless_root_of public_key); message] bound;
         data_at_ detail_share t_error_detail detail; constants_in_memory gv; initial_state_in_memory gv).

Definition verify_promises : funspecs := [stateful_root_from_signature_spec; verify_stateful_spec].

(* The functions proved, in the same order. *)
Definition verify_functions : list (ident * Clight.fundef) :=
  [(_shrincs_stateful_root_from_signature, Internal f_shrincs_stateful_root_from_signature);
   (_shrincs_verify_stateful, Internal f_shrincs_verify_stateful)].

Definition Gprog : funspecs :=
  verify_promises ++ signature_promises ++ trees_promises ++ wots_c_promises ++ message_digest_promises
  ++ tweakable_promises ++ stream_promises ++ standard_library.
