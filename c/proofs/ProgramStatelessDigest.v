(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The promises of the digest a signature without state signs (src/message_digest.h): H_msg_sl of the BIP, then the
   three parts that slh_dsa_digest_message takes from it. *)

Require Import VST.floyd.proofauto.
From ShrincsC Require Import library.
From ShrincsProofsC Require Export ProgramLibrary Memory.
From ShrincsProofsC Require Import SpecificationSha256 SpecificationHashes ProgramSha256 ProgramStandardLibrary
  ProgramStream ProgramTweakable ProgramMessageDigest ProgramSignature.
Local Open Scope Z_scope.

Definition t_digest_fields := Tstruct _shrincs_stateless_digest_fields noattr.

(* The four zeros that end H_msg_sl: a constant of the library. *)
Definition stateless_zeros_in_memory (gv : globals) : mpred :=
  bytes_at Ers (Zrepeat Byte.zero 4) (gv _mgf1_first_counter).

(* ---- H_msg_sl ---- *)

(* H_msg_sl of the BIP, from bytes to bytes. *)
Definition stateless_digest_bytes (randomizer pk_seed sl_root message : list byte) : list byte :=
  bytes_of (stateless_message_digest (byte_values randomizer) (byte_values pk_seed) (byte_values sl_root)
    (byte_values message)).

Definition stateless_message_digest_spec : ident * funspec :=
  DECLARE _shrincs_stateless_message_digest
  WITH engine_pointer : val, key : val, bound : val, digest : val, engine_share : share, key_share : share,
       bound_share : share, digest_share : share, randomizer : message_part, public_seed : message_part,
       root : message_part, others : list message_part, context_length : Z, gv : globals
  PRE [ tptr t_hash_engine, tptr t_digest_key, tptr t_bound_message, tptr tuchar ]
    PROP (writable_share engine_share; readable_share key_share; readable_share bound_share; writable_share digest_share;
          Forall (fun part => readable_share (part_share part)) ([randomizer; public_seed; root] ++ others);
          Forall hash_value_part [randomizer; public_seed; root];
          48 + Zlength (bound_bytes context_length others) < 2 ^ 61)
    PARAMS (engine_pointer; key; bound; digest)
    GLOBALS (gv)
    SEP (engine_at engine_share engine_pointer; digest_key_at key_share randomizer public_seed root key;
         parts_at [randomizer; public_seed; root]; bound_message_at bound_share context_length others bound;
         data_at_ digest_share (tarray tuchar 32) digest; constants_in_memory gv; initial_state_in_memory gv;
         stateless_zeros_in_memory gv)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (engine_at engine_share engine_pointer; digest_key_at key_share randomizer public_seed root key;
         parts_at [randomizer; public_seed; root]; bound_message_at bound_share context_length others bound;
         bytes_at digest_share (stateless_digest_bytes (part_bytes randomizer) (part_bytes public_seed) (part_bytes root)
           (bound_bytes context_length others)) digest;
         constants_in_memory gv; initial_state_in_memory gv; stateless_zeros_in_memory gv).

(* ---- The three parts of a digest ---- *)

Definition big_endian_value_spec : ident * funspec :=
  DECLARE _shrincs_big_endian_value
  WITH bytes_pointer : val, bytes_share : share, bytes : list byte
  PRE [ tptr tuchar, tulong ]
    PROP (readable_share bytes_share; Zlength bytes <= 8)
    PARAMS (bytes_pointer; Vlong (Int64.repr (Zlength bytes)))
    SEP (bytes_at bytes_share bytes bytes_pointer)
  POST [ tulong ]
    PROP ()
    RETURN (Vlong (Int64.repr (number_of bytes)))
    SEP (bytes_at bytes_share bytes bytes_pointer).

Definition fors_part (digest : list byte) : list byte := sublist 0 17 digest.
Definition tree_index_of (digest : list byte) : Z := number_of (sublist 17 22 digest) mod 2 ^ 36.
Definition key_pair_of (digest : list byte) : Z := number_of (sublist 22 24 digest) mod 2 ^ 9.

Definition digest_fields_at (fields_share : share) (digest : list byte) (fields : val) : mpred :=
  data_at fields_share t_digest_fields
    (map Vubyte (fors_part digest), (Vlong (Int64.repr (tree_index_of digest)), Vint (Int.repr (key_pair_of digest))))
    fields.

(* Where the 17 bytes for FORS are in the structure. *)
Definition fors_digest_in (fields : val) : val := field_address t_digest_fields (DOT _fors_digest) fields.

Definition split_stateless_digest_spec : ident * funspec :=
  DECLARE _shrincs_split_stateless_digest
  WITH fields : val, digest_pointer : val, fields_share : share, digest_share : share, digest : list byte
  PRE [ tptr t_digest_fields, tptr tuchar ]
    PROP (writable_share fields_share; readable_share digest_share; Zlength digest = 32)
    PARAMS (fields; digest_pointer)
    SEP (data_at_ fields_share t_digest_fields fields; bytes_at digest_share digest digest_pointer)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (digest_fields_at fields_share digest fields; bytes_at digest_share digest digest_pointer).

Definition stateless_digest_promises : funspecs :=
  [stateless_message_digest_spec; big_endian_value_spec; split_stateless_digest_spec].

(* The functions proved, in the same order. *)
Definition stateless_digest_functions : list (ident * Clight.fundef) :=
  [(_shrincs_stateless_message_digest, Internal f_shrincs_stateless_message_digest);
   (_shrincs_big_endian_value, Internal f_shrincs_big_endian_value);
   (_shrincs_split_stateless_digest, Internal f_shrincs_split_stateless_digest)].

Definition Gprog : funspecs :=
  stateless_digest_promises ++ message_digest_promises ++ tweakable_promises ++ stream_promises ++ standard_library.
