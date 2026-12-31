(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The stateful path of BIP 363 as its verifier walks it, written in Rocq line for line as in Lean
   (ShrincsProofs/Spec/Stateful.lean): a WOTS+C signature gives a public key, which is a leaf of the FXMSS tree,
   and the authentication path leads from this leaf to a root ("WOTS+C", "FXMSS"). *)

From Stdlib Require Import List ZArith.
From ShrincsProofsC Require Import SpecificationSha256 SpecificationIndexes SpecificationAddresses SpecificationHashes.
Import ListNotations.
Local Open Scope Z_scope.

(* x[first:last] of the BIP: the bytes from `first` up to but not including `last`. *)
Definition slice (bytes : list nat) (first last : nat) : list nat := firstn (last - first) (skipn first bytes).

(* from_bytes: the number whose big-endian encoding is these bytes. *)
Definition from_bytes (bytes : list nat) : Z := fold_left (fun value byte => 256 * value + Z.of_nat byte) bytes 0.

(* 2**WOTS_C_CHAIN_BITS - 1: the last index of a chain. *)
Definition chain_last_index : nat := 15.

(* FXMSS_HEIGHT: the height of the root of the FXMSS tree. *)
Definition fxmss_height : Z := 255.

(* wots_c_chain_iter: from `start` up to `stop`, each step hashes the value of the step before it, under the
   address of the chain with this step in it. *)
Definition wots_c_chain_iter (value : list nat) (start stop : nat) (pk_seed : list nat)
    (node_height node_index : Z) (chain_index : nat) : list nat :=
  fold_left (fun value step => tweakable_hash pk_seed
    (wots_c_hash_address node_height node_index (Z.of_nat chain_index) (Z.of_nat step)) value)
    (seq start (stop - start)) value.

(* wots_c_map_digest: the indexes a counter gives, none when their sum is not the constant sum. *)
Definition wots_c_map_digest (pk_seed message_digest : list nat) (node_height node_index counter : Z)
    : option (list nat) :=
  wots_c_constant_sum_indexes
    (grind_hash pk_seed (wots_c_grind_address node_height node_index) message_digest counter).

(* wots_c_pubkey_from_sig: the public key that a WOTS+C signature implies, none when its counter is refused. The
   signature is the counter on two bytes, then one value of 16 bytes for each of the 32 chains. *)
Definition wots_c_public_key_from_signature (signature message_digest pk_seed : list nat)
    (node_height node_index : Z) : option (list nat) :=
  option_map (fun indexes =>
    let chain_tips := map (fun chain =>
      wots_c_chain_iter (slice signature (2 + chain * 16) (2 + (chain + 1) * 16)) (nth chain indexes 0%nat)
        chain_last_index pk_seed node_height node_index chain) (seq 0 wots_c_chains) in
    tweakable_hash pk_seed (wots_c_public_key_address node_height node_index) (concat chain_tips))
    (wots_c_map_digest pk_seed message_digest node_height node_index (from_bytes (slice signature 0 2))).

(* One level of fxmss_pubkey_from_sig: the parent of `node`, the node of height `leaf_height + level` above the
   leaf, and of its sibling. The left child comes first. *)
Definition fxmss_parent (pk_seed : list nat) (leaf_height leaf_index : Z) (level : nat) (node sibling : list nat)
    : list nat :=
  let ancestor_index := leaf_index / 2 ^ Z.of_nat level in
  let parent := fxmss_tree_address (leaf_height + Z.of_nat level + 1) (ancestor_index / 2) in
  if ancestor_index mod 2 =? 0 then
    tweakable_hash pk_seed parent (node ++ sibling)
  else
    tweakable_hash pk_seed parent (sibling ++ node).

(* The climb of fxmss_pubkey_from_sig: one level for each of the `leaf_depth` nodes of the path. *)
Definition fxmss_climb (pk_seed : list nat) (leaf_height leaf_index : Z)
    (authentication_path leaf_public_key : list nat) (leaf_depth : nat) : list nat :=
  fold_left (fun node level => fxmss_parent pk_seed leaf_height leaf_index level node
    (slice authentication_path (level * 16) ((level + 1) * 16))) (seq 0 leaf_depth) leaf_public_key.

(* fxmss_pubkey_from_sig: the root that a stateful signature leads to, none when its counter is refused. *)
Definition fxmss_public_key_from_signature (leaf_index leaf_height : Z)
    (signature message_digest pk_seed : list nat) : option (list nat) :=
  option_map (fun leaf_public_key =>
    fxmss_climb pk_seed leaf_height leaf_index (skipn 514 signature) leaf_public_key
      (Z.to_nat (fxmss_height - leaf_height)))
    (wots_c_public_key_from_signature (slice signature 0 514) message_digest pk_seed leaf_height leaf_index).
