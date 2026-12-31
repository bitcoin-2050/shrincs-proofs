(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The stateless path of BIP 363 as its verifier walks it, written in Rocq line for line as in Lean
   (ShrincsProofs/Spec/Stateless.lean): SLH-DSA of FIPS 205 with the parameters of the BIP. A FORS signature gives a
   public key, which the hypertree signs, one XMSS tree on each of its five layers ("XMSS (stateless)", "Hypertree
   Signing", "FORS", "SLH-DSA"). *)

From Stdlib Require Import List ZArith Bool.
From ShrincsProofsC Require Import SpecificationBase2b SpecificationIndexes SpecificationSha256 SpecificationAddresses
  SpecificationHashes SpecificationStateful.
Import ListNotations.
Local Open Scope Z_scope.

(* SPHX_LAYER_COUNT, SPHX_XMSS_HEIGHT, SPHX_FORS_HEIGHT, SPHX_FORS_COUNT. *)
Definition hypertree_layers : nat := 5.
Definition xmss_tree_height : nat := 9.
Definition fors_tree_height : nat := 13.
Definition fors_trees : nat := 10.
(* SPHX_XMSS_SIGNATURE_SIZE: 35 values of a WOTS-TW signature and 9 nodes of a path. *)
Definition xmss_signature_size : nat := 704.
(* One tree of a FORS signature: one preimage and 13 nodes. *)
Definition fors_tree_signature_size : nat := 224.

(* The value of 16 bytes at a place, counted in values. *)
Definition value_at (bytes : list nat) (place : nat) : list nat := slice bytes (place * 16) ((place + 1) * 16).

(* wots_tw_chain_iter. *)
Definition wots_tw_chain_iter (value : list nat) (start stop : nat) (pk_seed : list nat)
    (layer tree_address keypair_index : Z) (chain_index : nat) : list nat :=
  fold_left (fun value step => tweakable_hash pk_seed
    (wots_tw_hash_address layer tree_address keypair_index (Z.of_nat chain_index) (Z.of_nat step)) value)
    (seq start (stop - start)) value.

(* wots_tw_pubkey_from_sig. *)
Definition wots_tw_public_key_from_signature (signature message pk_seed : list nat)
    (layer tree_address keypair_index : Z) : list nat :=
  let indexes := wots_tw_message_to_indexes message in
  let chain_tips := map (fun chain =>
    wots_tw_chain_iter (value_at signature chain) (nth chain indexes 0%nat) chain_last_index pk_seed layer tree_address
      keypair_index chain) (seq 0 (wots_tw_message_chains + wots_tw_checksum_chains)) in
  tweakable_hash pk_seed (wots_tw_public_key_address layer tree_address keypair_index) (concat chain_tips).

(* The two children of a parent in the order H takes them: a node of an even index is the left one. *)
Definition ordered_children (node_index : Z) (node sibling : list nat) : list nat :=
  if node_index mod 2 =? 0 then node ++ sibling else sibling ++ node.

(* xmss_pubkey_from_sig. *)
Definition xmss_public_key_from_signature (keypair_index : Z) (signature message pk_seed : list nat)
    (layer tree_address : Z) : list nat :=
  let leaf := wots_tw_public_key_from_signature (slice signature 0 560) message pk_seed layer tree_address
    keypair_index in
  let path := slice signature 560 704 in
  fold_left (fun node level =>
    let height := Z.of_nat level in
    tweakable_hash pk_seed
      (xmss_tree_address layer tree_address (height + 1) (keypair_index / 2 ^ (height + 1)))
      (ordered_children (keypair_index / 2 ^ height) node (value_at path level))) (seq 0 xmss_tree_height) leaf.

(* The loop of hypertree_verify: the root of each layer is the message that the next one signs. The layers from
   `layer` on, `count` of them. *)
Fixpoint hypertree_root (signature pk_seed : list nat) (count layer : nat) (message : list nat)
    (tree_index leaf_index : Z) : list nat :=
  match count with
  | O => message
  | S fewer =>
    let layer_signature := slice signature (layer * xmss_signature_size) ((layer + 1) * xmss_signature_size) in
    let root := xmss_public_key_from_signature leaf_index layer_signature message pk_seed (Z.of_nat layer) tree_index in
    hypertree_root signature pk_seed fewer (S layer) root (tree_index / 2 ^ Z.of_nat xmss_tree_height)
      (tree_index mod 2 ^ Z.of_nat xmss_tree_height)
  end.

(* The root of one tree of fors_pubkey_from_sig: the revealed preimage gives the leaf of index `tree_index`, counted
   across the forest, and the path leads to the root. *)
Definition fors_tree_root (tree_signature pk_seed : list nat) (layer tree_address keypair_index tree_index : Z)
    : list nat :=
  let leaf := tweakable_hash pk_seed (fors_tree_address layer tree_address keypair_index 0 tree_index)
    (value_at tree_signature 0) in
  fold_left (fun node level =>
    let height := Z.of_nat level in
    tweakable_hash pk_seed
      (fors_tree_address layer tree_address keypair_index (height + 1) (tree_index / 2 ^ (height + 1)))
      (ordered_children (tree_index / 2 ^ height) node (value_at tree_signature (level + 1))))
    (seq 0 fors_tree_height) leaf.

(* fors_pubkey_from_sig. *)
Definition fors_public_key_from_signature (signature message_digest pk_seed : list nat)
    (layer tree_address keypair_index : Z) : list nat :=
  let indexes := base2b message_digest fors_tree_height fors_trees in
  let roots := map (fun tree =>
    fors_tree_root (slice signature (tree * fors_tree_signature_size) ((tree + 1) * fors_tree_signature_size)) pk_seed layer tree_address keypair_index
      (Z.of_nat tree * 2 ^ Z.of_nat fors_tree_height + Z.of_nat (nth tree indexes 0%nat))) (seq 0 fors_trees) in
  tweakable_hash pk_seed (fors_roots_address layer tree_address keypair_index) (concat roots).

(* slh_dsa_verify, with slh_dsa_digest_message and the comparison of hypertree_verify. *)
Definition slh_dsa_verify (message signature context pk_seed sl_root : list nat) : bool :=
  if negb (Z.of_nat (length signature) =? 5776) then
    false
  else
    let contextualized_message :=
      big_endian 1 0 ++ big_endian 1 (Z.of_nat (length context)) ++ context ++ message in
    let digest := stateless_message_digest (slice signature 0 16) pk_seed sl_root contextualized_message in
    let tree_index := from_bytes (slice digest 17 22) mod 2 ^ 36 in
    let leaf_index := from_bytes (slice digest 22 24) mod 2 ^ Z.of_nat xmss_tree_height in
    let fors_public_key := fors_public_key_from_signature (slice signature 16 2256) (slice digest 0 17) pk_seed 0
      tree_index leaf_index in
    let root := hypertree_root (slice signature 2256 5776) pk_seed hypertree_layers 0 fors_public_key tree_index
      leaf_index in
    if list_eq_dec Nat.eq_dec root sl_root then true else false.
