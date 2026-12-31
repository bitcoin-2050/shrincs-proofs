(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The promise of the hypertree (src/verify.h): five layers, the root of each tree being the message that the tree above
   signs. *)

Require Import VST.floyd.proofauto.
From ShrincsC Require Import library.
From ShrincsProofsC Require Export ProgramLibrary Memory.
From ShrincsProofsC Require Import SpecificationSha256 SpecificationHashes SpecificationStateless ProgramSha256
  ProgramStandardLibrary ProgramStream ProgramTweakable ChainOrder ProgramWotsTw ProgramXmss.
Local Open Scope Z_scope.

Definition t_stateless_signature := Tstruct _shrincs_stateless_signature noattr.

(* For each layer, where its WOTS-TW signature and its path are, from the first byte of the hypertree signature. *)
Definition layer_pointers (layers_pointer : val) : list (val * val) :=
  map (fun layer => (offset_val (704 * layer) layers_pointer, offset_val (704 * layer + 560) layers_pointer)) (upto 5).

(* The root of the BIP, from bytes to bytes. *)
Definition hypertree_root_bytes (pk_seed layers fors_key : list byte) (tree_index leaf_index : Z) : list byte :=
  bytes_of (hypertree_root (byte_values layers) (byte_values pk_seed) hypertree_layers 0 (byte_values fors_key)
    tree_index leaf_index).

Definition hypertree_root_spec : ident * funspec :=
  DECLARE _shrincs_hypertree_root
  WITH hashes : val, root : val, view : val, key_pointer : val, layers_pointer : val, hashes_share : share,
       root_share : share, view_share : share, key_share : share, layers_share : share, pk_seed : list byte,
       layers : list byte, fors_key : list byte, tree_index : Z, leaf_index : Z, gv : globals
  PRE [ tptr t_tweakable_hash, tptr tuchar, tptr t_stateless_signature, tptr tuchar, tulong, tuint ]
    PROP (writable_share hashes_share; writable_share root_share; readable_share view_share; readable_share key_share;
          readable_share layers_share; Zlength layers = 3520; Zlength fors_key = 16; 0 <= tree_index < 2 ^ 64;
          0 <= leaf_index < 2 ^ 32)
    PARAMS (hashes; root; view; key_pointer; Vlong (Int64.repr tree_index); Vint (Int.repr leaf_index))
    GLOBALS (gv)
    SEP (hashes_at hashes_share pk_seed hashes; data_at_ root_share (tarray tuchar 16) root;
         field_at view_share t_stateless_signature (DOT _layers) (layer_pointers layers_pointer) view;
         bytes_at key_share fors_key key_pointer; bytes_at layers_share layers layers_pointer; constants_in_memory gv)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (hashes_at hashes_share pk_seed hashes;
         bytes_at root_share (hypertree_root_bytes pk_seed layers fors_key tree_index leaf_index) root;
         field_at view_share t_stateless_signature (DOT _layers) (layer_pointers layers_pointer) view;
         bytes_at key_share fors_key key_pointer; bytes_at layers_share layers layers_pointer; constants_in_memory gv).

Definition hypertree_promises : funspecs := [hypertree_root_spec].

(* The function proved. *)
Definition hypertree_functions : list (ident * Clight.fundef) :=
  [(_shrincs_hypertree_root, Internal f_shrincs_hypertree_root)].

Definition Gprog : funspecs :=
  hypertree_promises ++ xmss_promises ++ wots_tw_promises ++ tweakable_promises ++ stream_promises ++ standard_library.
