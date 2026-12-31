(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The promise of the climb of a tree of the hypertree (src/trees.h), from a leaf to the root: nine levels. *)

Require Import VST.floyd.proofauto.
From ShrincsC Require Import library.
From ShrincsProofsC Require Export ProgramLibrary Memory.
From ShrincsProofsC Require Import SpecificationSha256 SpecificationAddresses SpecificationHashes SpecificationStateless
  ProgramSha256 ProgramStandardLibrary ProgramStream ProgramTweakable ProgramStatelessAddresses.
Local Open Scope Z_scope.

(* `levels` levels of the loop of xmss_pubkey_from_sig. *)
Definition xmss_climb (pk_seed : list nat) (layer tree_address keypair_index : Z) (path leaf : list nat) (levels : nat)
    : list nat :=
  fold_left (fun node level =>
    let height := Z.of_nat level in
    tweakable_hash pk_seed
      (xmss_tree_address layer tree_address (height + 1) (keypair_index / 2 ^ (height + 1)))
      (ordered_children (keypair_index / 2 ^ height) node (value_at path level))) (seq 0 levels) leaf.

(* The node reached after some levels, from bytes to bytes. *)
Definition xmss_node (pk_seed : list byte) (layer tree_address keypair_index : Z) (path leaf : list byte) (levels : Z)
    : list byte :=
  bytes_of (xmss_climb (byte_values pk_seed) layer tree_address keypair_index (byte_values path) (byte_values leaf)
    (Z.to_nat levels)).

Definition xmss_root_in_tree_spec : ident * funspec :=
  DECLARE _shrincs_xmss_root_in_tree
  WITH hashes : val, root : val, leaf_pointer : val, tree : val, path_pointer : val, hashes_share : share,
       root_share : share, leaf_share : share, tree_share : share, path_share : share, pk_seed : list byte,
       leaf : list byte, layer : Z, tree_address : Z, keypair_index : Z, path : list byte, gv : globals
  PRE [ tptr t_tweakable_hash, tptr tuchar, tptr tuchar, tuint, tptr t_address_prefix, tptr tuchar ]
    PROP (writable_share hashes_share; writable_share root_share; readable_share leaf_share; readable_share tree_share;
          readable_share path_share; Zlength leaf = 16; Zlength path = 144; 0 <= layer < 256;
          0 <= tree_address < 2 ^ 64; 0 <= keypair_index < 2 ^ 32)
    PARAMS (hashes; root; leaf_pointer; Vint (Int.repr keypair_index); tree; path_pointer)
    GLOBALS (gv)
    SEP (hashes_at hashes_share pk_seed hashes; data_at_ root_share (tarray tuchar 16) root;
         bytes_at leaf_share leaf leaf_pointer; prefix_at tree_share layer tree_address tree;
         bytes_at path_share path path_pointer; constants_in_memory gv)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (hashes_at hashes_share pk_seed hashes;
         bytes_at root_share (xmss_node pk_seed layer tree_address keypair_index path leaf 9) root;
         bytes_at leaf_share leaf leaf_pointer; prefix_at tree_share layer tree_address tree;
         bytes_at path_share path path_pointer; constants_in_memory gv).

Definition xmss_promises : funspecs := [xmss_root_in_tree_spec].

(* The function proved. *)
Definition xmss_functions : list (ident * Clight.fundef) :=
  [(_shrincs_xmss_root_in_tree, Internal f_shrincs_xmss_root_in_tree)].

Definition Gprog : funspecs :=
  xmss_promises ++ stateless_addresses_promises ++ tweakable_promises ++ stream_promises ++ standard_library.
