(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The addresses of the path without state in C, and the hash of a parent from one child and its sibling. *)

Require Import VST.floyd.proofauto.
From ShrincsC Require Import library.
From ShrincsProofsC Require Import SpecificationSha256 SpecificationAddresses SpecificationHashes ProgramSha256
  ProgramStandardLibrary ProgramStream ProgramTweakable ProgramStatelessAddresses.
Local Open Scope Z_scope.

Lemma body_address_write_wots_tw_hash : semax_body Vprog Gprog f_shrincs_address_write_wots_tw_hash
  address_write_wots_tw_hash_spec.
Proof.
  start_function.
  forward_call (address, tree, address_share, tree_share, layer, tree_address, 0, keypair_index, chain_index, Int.repr 0).
  entailer!. apply derives_refl.
Qed.

Lemma body_address_write_wots_tw_public_key : semax_body Vprog Gprog f_shrincs_address_write_wots_tw_public_key
  address_write_wots_tw_public_key_spec.
Proof.
  start_function.
  forward_call (address, tree, address_share, tree_share, layer, tree_address, 1, keypair_index, Int.repr 0, Int.repr 0).
  entailer!. apply derives_refl.
Qed.

Lemma body_address_write_xmss_tree : semax_body Vprog Gprog f_shrincs_address_write_xmss_tree
  address_write_xmss_tree_spec.
Proof.
  start_function.
  forward_call (address, tree, address_share, tree_share, layer, tree_address, 2, Int.repr 0, node_height, node_index).
  entailer!. apply derives_refl.
Qed.

Lemma body_address_write_fors_tree : semax_body Vprog Gprog f_shrincs_address_write_fors_tree
  address_write_fors_tree_spec.
Proof.
  start_function.
  forward_call (address, tree, address_share, tree_share, layer, tree_address, 3, keypair_index, node_height, node_index).
  entailer!. apply derives_refl.
Qed.

Lemma body_address_write_fors_roots : semax_body Vprog Gprog f_shrincs_address_write_fors_roots
  address_write_fors_roots_spec.
Proof.
  start_function.
  forward_call (address, tree, address_share, tree_share, layer, tree_address, 4, keypair_index, Int.repr 0, Int.repr 0).
  entailer!. apply derives_refl.
Qed.

(* ---- The hash of a parent ---- *)

(* The last bit of an index says the side of its node. *)
Lemma last_bit : forall index, 0 <= index < 2 ^ 64 ->
  Int64.and (Int64.repr index) (Int64.repr (Int.unsigned (Int.repr 1))) = Int64.repr (index mod 2).
Proof.
  intros index inside. rewrite and64_repr. f_equal. change (Int.unsigned (Int.repr 1)) with (Z.ones 1).
  rewrite Z.land_ones by lia. reflexivity.
Qed.

Lemma body_parent_hash : semax_body Vprog Gprog f_shrincs_parent_hash parent_hash_spec.
Proof.
  start_function. rename H into address_length, H0 into node_length, H1 into sibling_length, H2 into index_range.
  pose proof (Z.mod_pos_bound node_index 2 ltac:(lia)) as parity_range.
  forward_if.
  - rewrite last_bit in H by assumption. assert (even_index : node_index mod 2 = 0)
      by (apply (f_equal Int64.unsigned) in H; rewrite Int64.unsigned_repr in H by rep_lia; exact H).
    assert (ordered : in_order node_index node sibling = node ++ sibling) by (unfold in_order; rewrite even_index; reflexivity).
    forward_call (hashes, output, address_pointer, node_pointer, sibling_pointer, hashes_share, output_share, address_share,
      node_share, sibling_share, pk_seed, address, node, sibling, gv).
    rewrite ordered. entailer!.
  - rewrite last_bit in H by assumption. assert (odd_index : node_index mod 2 <> 0)
      by (intros even_index; apply H; rewrite even_index; reflexivity).
    assert (ordered : in_order node_index node sibling = sibling ++ node)
      by (unfold in_order; destruct (Z.eqb_spec (node_index mod 2) 0); [contradiction | reflexivity]).
    forward_call (hashes, output, address_pointer, sibling_pointer, node_pointer, hashes_share, output_share, address_share,
      sibling_share, node_share, pk_seed, address, sibling, node, gv).
    rewrite ordered. entailer!.
Qed.
