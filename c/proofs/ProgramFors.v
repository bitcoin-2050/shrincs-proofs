(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The promises of the FORS signature (src/trees.h): ten trees that climb side by side, and the public key their roots
   give. *)

Require Import VST.floyd.proofauto.
From ShrincsC Require Import library.
From ShrincsProofsC Require Export ProgramLibrary Memory.
From ShrincsProofsC Require Import SpecificationBase2b SpecificationSha256 SpecificationAddresses SpecificationHashes
  SpecificationStateful SpecificationStateless ProgramSha256 ProgramStandardLibrary ProgramStream ProgramTweakable
  ProgramStatelessAddresses ChainOrder.
Local Open Scope Z_scope.

Definition t_fors_tree := Tstruct _shrincs_fors_tree_signature noattr.

(* A signature holds, for each tree, the revealed preimage then the 13 nodes of its path: 14 values of 16 bytes. *)
Definition fors_value (signature : list byte) (tree place : Z) : list byte :=
  sublist (224 * tree + 16 * place) (224 * tree + 16 * place + 16) signature.

(* The two pointers of each tree, from the first byte of the signature. *)
Definition fors_pointers (signature_pointer : val) : list (val * val) :=
  map (fun tree => (offset_val (224 * tree) signature_pointer, offset_val (224 * tree + 16) signature_pointer)) (upto 10).
Definition fors_trees_at (trees_share : share) (signature_pointer trees : val) : mpred :=
  data_at trees_share (tarray t_fors_tree 10) (fors_pointers signature_pointer) trees.

(* The leaf each tree reveals, counted across the forest. *)
Definition fors_leaf (digest : list byte) (tree : Z) : Z :=
  tree * 2 ^ 13 + Z.of_nat (nth (Z.to_nat tree) (base2b (byte_values digest) 13 10) 0%nat).

Definition fors_leaves_at (leaves_share : share) (digest : list byte) (leaves : val) : mpred :=
  data_at leaves_share (tarray tuint 10) (map (fun tree => Vint (Int.repr (fors_leaf digest tree))) (upto 10)) leaves.

Definition fors_leaf_indexes_spec : ident * funspec :=
  DECLARE _shrincs_fors_leaf_indexes
  WITH leaves : val, digest_pointer : val, leaves_share : share, digest_share : share, digest : list byte
  PRE [ tptr tuint, tptr tuchar ]
    PROP (writable_share leaves_share; readable_share digest_share; Zlength digest = 17)
    PARAMS (leaves; digest_pointer)
    SEP (data_at_ leaves_share (tarray tuint 10) leaves; bytes_at digest_share digest digest_pointer)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (fors_leaves_at leaves_share digest leaves; bytes_at digest_share digest digest_pointer).

(* ---- The climb ---- *)

(* Which FORS key of the hypertree, and the signature it checks. *)
Record fors_key := {
  key_layer : Z;
  key_tree : Z;
  key_pair : Z;
  key_seed : list byte;
  key_digest : list byte;
  key_signature : list byte }.

Definition good_fors_key (key : fors_key) : Prop :=
  0 <= key_layer key < 256 /\ 0 <= key_tree key < 2 ^ 64 /\ 0 <= key_pair key < 2 ^ 32 /\ Zlength (key_seed key) = 16 /\
  Zlength (key_digest key) = 17 /\ Zlength (key_signature key) = 2240.

(* The address of the node of a tree after `levels` levels, and the node. *)
Definition fors_address (key : fors_key) (levels tree : Z) : list byte :=
  bytes_of (fors_tree_address (key_layer key) (key_tree key) (key_pair key) levels
    (fors_leaf (key_digest key) tree / 2 ^ levels)).

Fixpoint fors_node (key : fors_key) (levels : nat) (tree : Z) : list byte :=
  match levels with
  | O => tweakable_hash_bytes (key_seed key) (fors_address key 0 tree) (fors_value (key_signature key) tree 0)
  | S fewer => tweakable_hash_bytes (key_seed key) (fors_address key (Z.of_nat fewer + 1) tree)
      (in_order (fors_leaf (key_digest key) tree / 2 ^ Z.of_nat fewer) (fors_node key fewer tree)
        (fors_value (key_signature key) tree (Z.of_nat fewer + 1)))
  end.

Definition fors_nodes (key : fors_key) (levels : Z) : list (list byte) := map (fors_node key (Z.to_nat levels)) (upto 10).

(* The block that gives the node of a tree one level up. *)
Definition fors_block (key : fors_key) (level tree : Z) : list byte :=
  padded_tail (fors_address key (level + 1) tree
    ++ in_order (fors_leaf (key_digest key) tree / 2 ^ level) (fors_node key (Z.to_nat level) tree)
         (fors_value (key_signature key) tree (level + 1))).

Definition fors_parent_blocks_spec : ident * funspec :=
  DECLARE _shrincs_fors_parent_blocks
  WITH blocks : val, nodes : val, trees : val, leaves : val, prefix : val, signature_pointer : val,
       trees_share : share, prefix_share : share, signature_share : share, key : fors_key, level : Z
  PRE [ tptr t_block, tptr t_hash_value, tptr t_fors_tree, tptr tuint, tuint, tptr t_address_prefix, tuint ]
    PROP (readable_share trees_share; readable_share prefix_share; readable_share signature_share; good_fors_key key;
          0 <= level < 13)
    PARAMS (blocks; nodes; trees; leaves; Vint (Int.repr level); prefix; Vint (Int.repr (key_pair key)))
    SEP (data_at_ Tsh (tarray tuchar 640) blocks; bytes_at Tsh (concat (fors_nodes key level)) nodes;
         fors_trees_at trees_share signature_pointer trees; fors_leaves_at Tsh (key_digest key) leaves;
         prefix_at prefix_share (key_layer key) (key_tree key) prefix;
         bytes_at signature_share (key_signature key) signature_pointer)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (bytes_at Tsh (concat (map (fors_block key level) (upto 10))) blocks;
         bytes_at Tsh (concat (fors_nodes key level)) nodes; fors_trees_at trees_share signature_pointer trees;
         fors_leaves_at Tsh (key_digest key) leaves; prefix_at prefix_share (key_layer key) (key_tree key) prefix;
         bytes_at signature_share (key_signature key) signature_pointer).

(* The public key the signature implies, as the BIP gives it. *)
Definition fors_public_key (key : fors_key) : list byte :=
  bytes_of (fors_public_key_from_signature (byte_values (key_signature key)) (byte_values (key_digest key))
    (byte_values (key_seed key)) (key_layer key) (key_tree key) (key_pair key)).

Definition fors_public_key_in_tree_spec : ident * funspec :=
  DECLARE _shrincs_fors_public_key_in_tree
  WITH hashes : val, public_key : val, trees : val, digest_pointer : val, prefix : val, signature_pointer : val,
       hashes_share : share, output_share : share, trees_share : share, digest_share : share, prefix_share : share,
       signature_share : share, key : fors_key, gv : globals
  PRE [ tptr t_tweakable_hash, tptr tuchar, tptr t_fors_tree, tptr tuchar, tptr t_address_prefix, tuint ]
    PROP (writable_share hashes_share; writable_share output_share; readable_share trees_share;
          readable_share digest_share; readable_share prefix_share; readable_share signature_share; good_fors_key key)
    PARAMS (hashes; public_key; trees; digest_pointer; prefix; Vint (Int.repr (key_pair key)))
    GLOBALS (gv)
    SEP (hashes_at hashes_share (key_seed key) hashes; data_at_ output_share (tarray tuchar 16) public_key;
         fors_trees_at trees_share signature_pointer trees; bytes_at digest_share (key_digest key) digest_pointer;
         prefix_at prefix_share (key_layer key) (key_tree key) prefix;
         bytes_at signature_share (key_signature key) signature_pointer; constants_in_memory gv)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (hashes_at hashes_share (key_seed key) hashes; bytes_at output_share (fors_public_key key) public_key;
         fors_trees_at trees_share signature_pointer trees; bytes_at digest_share (key_digest key) digest_pointer;
         prefix_at prefix_share (key_layer key) (key_tree key) prefix;
         bytes_at signature_share (key_signature key) signature_pointer; constants_in_memory gv).

Definition fors_promises : funspecs := [fors_leaf_indexes_spec; fors_parent_blocks_spec; fors_public_key_in_tree_spec].

(* The functions proved, in the same order. *)
Definition fors_functions : list (ident * Clight.fundef) :=
  [(_shrincs_fors_leaf_indexes, Internal f_shrincs_fors_leaf_indexes);
   (_shrincs_fors_parent_blocks, Internal f_shrincs_fors_parent_blocks);
   (_shrincs_fors_public_key_in_tree, Internal f_shrincs_fors_public_key_in_tree)].
