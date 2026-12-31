(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The promise of WOTS-TW (src/wots.h): the public key that a signature implies, for a key pair of a tree of the
   hypertree. *)

Require Import VST.floyd.proofauto.
From ShrincsC Require Import library.
From ShrincsProofsC Require Export ProgramLibrary Memory.
From ShrincsProofsC Require Import SpecificationSha256 SpecificationHashes SpecificationStateless ProgramSha256
  ProgramStandardLibrary ProgramStream ProgramTweakable.
Local Open Scope Z_scope.

(* The public key of the BIP, from bytes to bytes. *)
Definition wots_tw_key (pk_seed chain_values message : list byte) (layer tree_address keypair_index : Z) : list byte :=
  bytes_of (wots_tw_public_key_from_signature (byte_values chain_values) (byte_values message) (byte_values pk_seed)
    layer tree_address keypair_index).

Definition wots_tw_public_key_in_tree_spec : ident * funspec :=
  DECLARE _shrincs_wots_tw_public_key_in_tree
  WITH hashes : val, public_key : val, values_pointer : val, message_pointer : val, tree : val, hashes_share : share,
       key_share : share, values_share : share, message_share : share, tree_share : share, pk_seed : list byte,
       chain_values : list byte, message : list byte, layer : Z, tree_address : Z, keypair_index : Z, gv : globals
  PRE [ tptr t_tweakable_hash, tptr tuchar, tptr tuchar, tptr tuchar, tptr t_address_prefix, tuint ]
    PROP (writable_share hashes_share; writable_share key_share; readable_share values_share;
          readable_share message_share; readable_share tree_share; Zlength chain_values = 560; Zlength message = 16;
          0 <= layer < 256; 0 <= tree_address < 2 ^ 64; 0 <= keypair_index < 2 ^ 32)
    PARAMS (hashes; public_key; values_pointer; message_pointer; tree; Vint (Int.repr keypair_index))
    GLOBALS (gv)
    SEP (hashes_at hashes_share pk_seed hashes; data_at_ key_share (tarray tuchar 16) public_key;
         bytes_at values_share chain_values values_pointer; bytes_at message_share message message_pointer;
         prefix_at tree_share layer tree_address tree; constants_in_memory gv)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (hashes_at hashes_share pk_seed hashes;
         bytes_at key_share (wots_tw_key pk_seed chain_values message layer tree_address keypair_index) public_key;
         bytes_at values_share chain_values values_pointer; bytes_at message_share message message_pointer;
         prefix_at tree_share layer tree_address tree; constants_in_memory gv).

Definition wots_tw_promises : funspecs := [wots_tw_public_key_in_tree_spec].

(* The function proved. *)
Definition wots_tw_functions : list (ident * Clight.fundef) :=
  [(_shrincs_wots_tw_public_key_in_tree, Internal f_shrincs_wots_tw_public_key_in_tree)].
