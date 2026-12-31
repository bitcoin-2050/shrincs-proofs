(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The promises of the addresses of the path without state (src/address.h), and of the hash of a parent (src/trees.h),
   which every climb uses. *)

Require Import VST.floyd.proofauto.
From ShrincsC Require Import library.
From ShrincsProofsC Require Export ProgramLibrary Memory.
From ShrincsProofsC Require Import SpecificationSha256 SpecificationAddresses SpecificationHashes ProgramSha256
  ProgramStandardLibrary ProgramStream ProgramTweakable.
Local Open Scope Z_scope.

(* ---- The addresses ---- *)

(* An address of one key pair of the tree at `layer` and `tree_address`. *)
Definition key_pair_address_spec (function : ident) (address_of : Z -> Z -> Z -> list nat) : ident * funspec :=
  DECLARE function
  WITH address : val, tree : val, address_share : share, tree_share : share, layer : Z, tree_address : Z,
       keypair_index : int
  PRE [ tptr t_address, tptr t_address_prefix, tuint ]
    PROP (writable_share address_share; readable_share tree_share; 0 <= layer < 256; 0 <= tree_address < 2 ^ 64)
    PARAMS (address; tree; Vint keypair_index)
    SEP (data_at_ address_share t_address address; prefix_at tree_share layer tree_address tree)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (bytes_at address_share (bytes_of (address_of layer tree_address (Int.unsigned keypair_index))) address;
         prefix_at tree_share layer tree_address tree).

Definition address_write_wots_tw_public_key_spec :=
  key_pair_address_spec _shrincs_address_write_wots_tw_public_key wots_tw_public_key_address.
Definition address_write_fors_roots_spec := key_pair_address_spec _shrincs_address_write_fors_roots fors_roots_address.

Definition address_write_wots_tw_hash_spec : ident * funspec :=
  DECLARE _shrincs_address_write_wots_tw_hash
  WITH address : val, tree : val, address_share : share, tree_share : share, layer : Z, tree_address : Z,
       keypair_index : int, chain_index : int
  PRE [ tptr t_address, tptr t_address_prefix, tuint, tuint ]
    PROP (writable_share address_share; readable_share tree_share; 0 <= layer < 256; 0 <= tree_address < 2 ^ 64)
    PARAMS (address; tree; Vint keypair_index; Vint chain_index)
    SEP (data_at_ address_share t_address address; prefix_at tree_share layer tree_address tree)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (bytes_at address_share (bytes_of (wots_tw_hash_address layer tree_address (Int.unsigned keypair_index)
           (Int.unsigned chain_index) 0)) address;
         prefix_at tree_share layer tree_address tree).

Definition address_write_xmss_tree_spec : ident * funspec :=
  DECLARE _shrincs_address_write_xmss_tree
  WITH address : val, tree : val, address_share : share, tree_share : share, layer : Z, tree_address : Z,
       node_height : int, node_index : int
  PRE [ tptr t_address, tptr t_address_prefix, tuint, tuint ]
    PROP (writable_share address_share; readable_share tree_share; 0 <= layer < 256; 0 <= tree_address < 2 ^ 64)
    PARAMS (address; tree; Vint node_height; Vint node_index)
    SEP (data_at_ address_share t_address address; prefix_at tree_share layer tree_address tree)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (bytes_at address_share (bytes_of (xmss_tree_address layer tree_address (Int.unsigned node_height)
           (Int.unsigned node_index))) address;
         prefix_at tree_share layer tree_address tree).

Definition address_write_fors_tree_spec : ident * funspec :=
  DECLARE _shrincs_address_write_fors_tree
  WITH address : val, tree : val, address_share : share, tree_share : share, layer : Z, tree_address : Z,
       keypair_index : int, node_height : int, node_index : int
  PRE [ tptr t_address, tptr t_address_prefix, tuint, tuint, tuint ]
    PROP (writable_share address_share; readable_share tree_share; 0 <= layer < 256; 0 <= tree_address < 2 ^ 64)
    PARAMS (address; tree; Vint keypair_index; Vint node_height; Vint node_index)
    SEP (data_at_ address_share t_address address; prefix_at tree_share layer tree_address tree)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (bytes_at address_share (bytes_of (fors_tree_address layer tree_address (Int.unsigned keypair_index)
           (Int.unsigned node_height) (Int.unsigned node_index))) address;
         prefix_at tree_share layer tree_address tree).

(* ---- The hash of a parent ---- *)

(* The two children in the order H takes them: a node of an even index is the left one. *)
Definition in_order (node_index : Z) (node sibling : list byte) : list byte :=
  if node_index mod 2 =? 0 then node ++ sibling else sibling ++ node.

(* The output is a place of its own, apart from the node and its sibling. *)
Definition parent_hash_spec : ident * funspec :=
  DECLARE _shrincs_parent_hash
  WITH hashes : val, output : val, address_pointer : val, node_pointer : val, sibling_pointer : val,
       hashes_share : share, output_share : share, address_share : share, node_share : share, sibling_share : share,
       pk_seed : list byte, address : list byte, node : list byte, sibling : list byte, node_index : Z, gv : globals
  PRE [ tptr t_tweakable_hash, tptr tuchar, tptr t_address, tptr tuchar, tptr tuchar, tulong ]
    PROP (writable_share hashes_share; writable_share output_share; readable_share address_share;
          readable_share node_share; readable_share sibling_share; Zlength address = 22; Zlength node = 16;
          Zlength sibling = 16; 0 <= node_index < 2 ^ 64)
    PARAMS (hashes; output; address_pointer; node_pointer; sibling_pointer; Vlong (Int64.repr node_index))
    GLOBALS (gv)
    SEP (hashes_at hashes_share pk_seed hashes; data_at_ output_share (tarray tuchar 16) output;
         bytes_at address_share address address_pointer; bytes_at node_share node node_pointer;
         bytes_at sibling_share sibling sibling_pointer; constants_in_memory gv)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (hashes_at hashes_share pk_seed hashes;
         bytes_at output_share (tweakable_hash_bytes pk_seed address (in_order node_index node sibling)) output;
         bytes_at address_share address address_pointer; bytes_at node_share node node_pointer;
         bytes_at sibling_share sibling sibling_pointer; constants_in_memory gv).

Definition stateless_addresses_promises : funspecs :=
  [address_write_wots_tw_hash_spec; address_write_wots_tw_public_key_spec; address_write_xmss_tree_spec;
   address_write_fors_tree_spec; address_write_fors_roots_spec; parent_hash_spec].

(* The functions proved, in the same order. *)
Definition stateless_addresses_functions : list (ident * Clight.fundef) :=
  [(_shrincs_address_write_wots_tw_hash, Internal f_shrincs_address_write_wots_tw_hash);
   (_shrincs_address_write_wots_tw_public_key, Internal f_shrincs_address_write_wots_tw_public_key);
   (_shrincs_address_write_xmss_tree, Internal f_shrincs_address_write_xmss_tree);
   (_shrincs_address_write_fors_tree, Internal f_shrincs_address_write_fors_tree);
   (_shrincs_address_write_fors_roots, Internal f_shrincs_address_write_fors_roots);
   (_shrincs_parent_hash, Internal f_shrincs_parent_hash)].

Definition Gprog : funspecs :=
  stateless_addresses_promises ++ tweakable_promises ++ stream_promises ++ standard_library.
