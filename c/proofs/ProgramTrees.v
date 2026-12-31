(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The promise of the climb of the FXMSS tree (src/trees.h), from a leaf to the root. *)

Require Import VST.floyd.proofauto.
From ShrincsC Require Import library.
From ShrincsProofsC Require Export ProgramLibrary Memory.
From ShrincsProofsC Require Import SpecificationSha256 SpecificationHashes SpecificationStateful ProgramSha256
  ProgramStandardLibrary ProgramStream ProgramTweakable ProgramStatelessAddresses.
Local Open Scope Z_scope.

Definition t_fxmss_leaf := Tstruct _shrincs_fxmss_leaf noattr.

Definition leaf_at (leaf_share : share) (height index : Z) (leaf : val) : mpred :=
  data_at leaf_share t_fxmss_leaf (Vint (Int.repr height), Vint (Int.repr index)) leaf.

(* The node reached after some levels. *)
Definition climbed (pk_seed : list byte) (height index : Z) (path leaf_key : list byte) (levels : Z) : list byte :=
  bytes_of (fxmss_climb (byte_values pk_seed) height index (byte_values path) (byte_values leaf_key) (Z.to_nat levels)).

Definition fxmss_root_from_leaf_spec : ident * funspec :=
  DECLARE _shrincs_fxmss_root_from_leaf
  WITH hashes : val, root : val, key_pointer : val, leaf : val, path_pointer : val, hashes_share : share,
       root_share : share, key_share : share, leaf_share : share, path_share : share, pk_seed : list byte,
       leaf_key : list byte, height : Z, index : Z, path : list byte, levels : Z, gv : globals
  PRE [ tptr t_tweakable_hash, tptr tuchar, tptr tuchar, tptr t_fxmss_leaf, tptr tuchar, tulong ]
    PROP (writable_share hashes_share; writable_share root_share; readable_share key_share; readable_share leaf_share;
          readable_share path_share; Zlength leaf_key = 16; 0 <= height; 0 <= levels; height + levels <= 255;
          0 <= index < 2 ^ 32; Zlength path = (16 * levels)%Z)
    PARAMS (hashes; root; key_pointer; leaf; path_pointer; Vlong (Int64.repr levels))
    GLOBALS (gv)
    SEP (hashes_at hashes_share pk_seed hashes; data_at_ root_share (tarray tuchar 16) root;
         bytes_at key_share leaf_key key_pointer; leaf_at leaf_share height index leaf;
         bytes_at path_share path path_pointer; constants_in_memory gv)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (hashes_at hashes_share pk_seed hashes; bytes_at root_share (climbed pk_seed height index path leaf_key levels) root;
         bytes_at key_share leaf_key key_pointer; leaf_at leaf_share height index leaf;
         bytes_at path_share path path_pointer; constants_in_memory gv).

Definition trees_promises : funspecs := [fxmss_root_from_leaf_spec].

(* The function proved. *)
Definition trees_functions : list (ident * Clight.fundef) :=
  [(_shrincs_fxmss_root_from_leaf, Internal f_shrincs_fxmss_root_from_leaf)].

Definition Gprog : funspecs :=
  trees_promises ++ stateless_addresses_promises ++ tweakable_promises ++ stream_promises ++ standard_library.
