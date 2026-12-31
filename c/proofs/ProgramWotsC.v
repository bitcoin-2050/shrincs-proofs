(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The promises of WOTS+C (src/wots.h): the public key that the signature of a leaf implies, or the refusal of its
   counter. *)

Require Import VST.floyd.proofauto.
From ShrincsC Require Import library.
From ShrincsProofsC Require Export ProgramLibrary Memory.
From ShrincsProofsC Require Import SpecificationSha256 SpecificationHashes SpecificationStateful ProgramSha256
  ProgramStandardLibrary ProgramStream ProgramTweakable ProgramChains.
Local Open Scope Z_scope.

(* The steps from each start index to the last index of its chain. *)
Definition steps_left (last_index : Z) (starts : list byte) : list byte :=
  map (fun start => Byte.repr (last_index - Byte.unsigned start)) starts.

Definition remaining_steps_spec : ident * funspec :=
  DECLARE _shrincs_remaining_steps
  WITH steps : val, starts_pointer : val, steps_share : share, starts_share : share, starts : list byte,
       last_index : Z
  PRE [ tptr tuchar, tptr tuchar, tulong, tuint ]
    PROP (writable_share steps_share; readable_share starts_share; Zlength starts <= 140; 0 <= last_index < 256;
          Forall (fun start => Byte.unsigned start <= last_index) starts)
    PARAMS (steps; starts_pointer; Vlong (Int64.repr (Zlength starts)); Vint (Int.repr last_index))
    SEP (data_at_ steps_share (tarray tuchar (Zlength starts)) steps; bytes_at starts_share starts starts_pointer)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (bytes_at steps_share (steps_left last_index starts) steps; bytes_at starts_share starts starts_pointer).

(* The signature of a leaf as the BIP writes it: its counter on two bytes, then the value of each chain. *)
Definition wots_c_signature (counter : Z) (chain_values : list byte) : list nat :=
  big_endian 2 counter ++ byte_values chain_values.

Definition wots_c_key (pk_seed : list byte) (counter : Z) (chain_values digest : list byte) (height index : Z)
    : option (list nat) :=
  wots_c_public_key_from_signature (wots_c_signature counter chain_values) (byte_values digest) (byte_values pk_seed)
    height index.

(* What a function that may find no hash value leaves at its output. *)
Definition found_at (output_share : share) (found : option (list nat)) (output : val) : mpred :=
  match found with
  | Some value => bytes_at output_share (bytes_of value) output
  | None => data_at_ output_share (tarray tuchar 16) output
  end.
Definition is_found (found : option (list nat)) : val :=
  Vint (match found with Some _ => Int.one | None => Int.zero end).

Definition wots_c_public_key_from_signature_spec : ident * funspec :=
  DECLARE _shrincs_wots_c_public_key_from_signature
  WITH hashes : val, public_key : val, values_pointer : val, digest_pointer : val, leaf : val, hashes_share : share,
       key_share : share, values_share : share, digest_share : share, leaf_share : share, pk_seed : list byte,
       counter : Z, chain_values : list byte, digest : list byte, height : Z, index : Z, gv : globals
  PRE [ tptr t_tweakable_hash, tptr tuchar, tushort, tptr tuchar, tptr tuchar, tptr t_address_prefix ]
    PROP (writable_share hashes_share; writable_share key_share; readable_share values_share;
          readable_share digest_share; readable_share leaf_share; 0 <= counter < 2 ^ 16; Zlength chain_values = 512;
          Zlength digest = 32; 0 <= height < 256; 0 <= index < 2 ^ 64)
    PARAMS (hashes; public_key; Vint (Int.repr counter); values_pointer; digest_pointer; leaf)
    GLOBALS (gv)
    SEP (hashes_at hashes_share pk_seed hashes; data_at_ key_share (tarray tuchar 16) public_key;
         bytes_at values_share chain_values values_pointer; bytes_at digest_share digest digest_pointer;
         prefix_at leaf_share height index leaf; constants_in_memory gv)
  POST [ tint ]
    PROP ()
    RETURN (is_found (wots_c_key pk_seed counter chain_values digest height index))
    SEP (hashes_at hashes_share pk_seed hashes;
         found_at key_share (wots_c_key pk_seed counter chain_values digest height index) public_key;
         bytes_at values_share chain_values values_pointer; bytes_at digest_share digest digest_pointer;
         prefix_at leaf_share height index leaf; constants_in_memory gv).

Definition wots_c_promises : funspecs := [remaining_steps_spec; wots_c_public_key_from_signature_spec].

(* The functions proved, in the same order. *)
Definition wots_c_functions : list (ident * Clight.fundef) :=
  [(_shrincs_remaining_steps, Internal f_shrincs_remaining_steps);
   (_shrincs_wots_c_public_key_from_signature, Internal f_shrincs_wots_c_public_key_from_signature)].
