(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The climb of a tree of the hypertree in C (src/trees.h): nine levels, as in xmss_pubkey_from_sig of the BIP. *)

Require Import VST.floyd.proofauto.
From ShrincsC Require Import library.
From ShrincsProofsC Require Import SpecificationSha256 SpecificationAddresses SpecificationHashes SpecificationStateful
  SpecificationStateless ProgramSha256 ProgramStandardLibrary ProgramStream ProgramTweakable ChainOrder ProgramChains
  ProgramStatelessAddresses ProgramXmss HashFacts BigEndian Cells VerifStream VerifDigest VerifAddresses VerifTweakable
  VerifChains StatefulFacts VerifTrees.
Local Open Scope Z_scope.

(* ---- One level ---- *)

Definition parent_in_tree (layer tree_address keypair_index level : Z) : list byte :=
  bytes_of (xmss_tree_address layer tree_address (level + 1) (ancestor keypair_index (level + 1))).

Lemma in_order_of_the_bip : forall node_index node sibling,
  byte_values (in_order node_index node sibling)
  = ordered_children node_index (byte_values node) (byte_values sibling).
Proof.
  intros. unfold in_order, ordered_children. destruct (_ =? 0); apply byte_values_app.
Qed.

Lemma value_at_of_bytes : forall bytes place, 0 <= place ->
  value_at (byte_values bytes) (Z.to_nat place) = byte_values (sibling_at bytes place).
Proof.
  intros bytes place nonnegative. unfold value_at, slice, sibling_at, sublist.
  rewrite byte_values_skipn, byte_values_firstn, skipn_firstn_comm. f_equal; [lia |]. f_equal. lia.
Qed.

Lemma xmss_node_none : forall pk_seed layer tree_address keypair_index path leaf,
  xmss_node pk_seed layer tree_address keypair_index path leaf 0 = leaf.
Proof. intros. unfold xmss_node, xmss_climb. cbn [Z.to_nat seq fold_left]. apply bytes_of_byte_values. Qed.

(* A node of the climb is a hash: its numbers are bytes. *)
Lemma xmss_climb_is_bytes : forall pk_seed layer tree_address keypair_index path leaf count,
  byte_values (bytes_of (xmss_climb (byte_values pk_seed) layer tree_address keypair_index (byte_values path)
    (byte_values leaf) count))
  = xmss_climb (byte_values pk_seed) layer tree_address keypair_index (byte_values path) (byte_values leaf) count.
Proof.
  intros. induction count as [| count induction_hypothesis].
  - unfold xmss_climb. cbn [seq fold_left]. rewrite bytes_of_byte_values. reflexivity.
  - unfold xmss_climb in *. rewrite seq_S, fold_left_app. cbn [fold_left Nat.add]. set (node := fold_left _ _ _) in *.
    assert (sibling_is_bytes : value_at (byte_values path) count = byte_values (sibling_at path (Z.of_nat count)))
      by (rewrite <- value_at_of_bytes, Nat2Z.id by lia; reflexivity).
    rewrite <- induction_hypothesis, sibling_is_bytes, <- in_order_of_the_bip. unfold xmss_tree_address.
    rewrite <- byte_values_of_an_address, <- byte_values_of_tweakable_hash, bytes_of_byte_values. reflexivity.
Qed.

Lemma xmss_node_next : forall pk_seed layer tree_address keypair_index path leaf level, 0 <= level ->
  tweakable_hash_bytes pk_seed (parent_in_tree layer tree_address keypair_index level)
    (in_order (ancestor keypair_index level) (xmss_node pk_seed layer tree_address keypair_index path leaf level)
      (sibling_at path level))
  = xmss_node pk_seed layer tree_address keypair_index path leaf (level + 1).
Proof.
  intros pk_seed layer tree_address keypair_index path leaf level nonnegative. unfold xmss_node at 2.
  replace (Z.to_nat (level + 1)) with (S (Z.to_nat level)) by lia.
  unfold xmss_climb. rewrite seq_S, fold_left_app. cbn [fold_left Nat.add].
  change (fold_left _ (seq 0 (Z.to_nat level)) (byte_values leaf))
    with (xmss_climb (byte_values pk_seed) layer tree_address keypair_index (byte_values path) (byte_values leaf)
      (Z.to_nat level)).
  rewrite value_at_of_bytes, Z2Nat.id by lia.
  unfold tweakable_hash_bytes, parent_in_tree, xmss_node. rewrite in_order_of_the_bip, xmss_climb_is_bytes.
  unfold xmss_tree_address at 1. rewrite byte_values_of_an_address. reflexivity.
Qed.

Lemma xmss_node_length : forall pk_seed layer tree_address keypair_index path leaf level, 0 <= level ->
  Zlength leaf = 16 -> Zlength (xmss_node pk_seed layer tree_address keypair_index path leaf level) = 16.
Proof.
  intros pk_seed layer tree_address keypair_index path leaf level nonnegative leaf_length.
  destruct (Z.eq_dec level 0) as [none | some]; [subst level; rewrite xmss_node_none; exact leaf_length |].
  replace level with (level - 1 + 1) by lia. rewrite <- xmss_node_next by lia. apply tweakable_hash_length.
Qed.

(* ---- The climb ---- *)

Lemma shifted_index : forall index level, 0 <= index < 2 ^ 32 -> 0 <= level < 32 ->
  Int.shru (Int.repr index) (Int.repr level) = Int.repr (ancestor index level).
Proof.
  intros index level index_range level_range. change (2 ^ 32) with 4294967296 in index_range.
  rewrite Int.shru_div_two_p, two_p_correct, !Int.unsigned_repr by rep_lia. reflexivity.
Qed.

Lemma ancestor_range : forall index level, 0 <= index < 2 ^ 32 -> 0 <= level -> 0 <= ancestor index level < 2 ^ 32.
Proof.
  intros index level index_range level_low. unfold ancestor.
  assert (0 < 2 ^ level) by (apply Z.pow_pos_nonneg; lia).
  split; [apply Z.div_pos; lia |]. apply Z.div_lt_upper_bound; [assumption |]. nia.
Qed.

Lemma body_xmss_root_in_tree : semax_body Vprog ProgramXmss.Gprog f_shrincs_xmss_root_in_tree xmss_root_in_tree_spec.
Proof.
  start_function. rename H into leaf_length, H0 into path_length, H1 into layer_range, H2 into tree_range,
    H3 into keypair_range.
  forward_call (v_node, leaf_pointer, Tsh, leaf_share, leaf).
  { rewrite leaf_length. entailer!. }
  { rewrite leaf_length. cancel. }
  forward_for_simple_bound 9 (EX level : Z,
    PROP ()
    LOCAL (lvar _parent_node (tarray tuchar 16) v_parent_node; lvar _parent t_address v_parent;
           lvar _node (tarray tuchar 16) v_node; gvars gv; temp _hashes hashes; temp _root root;
           temp _keypair_index (Vint (Int.repr keypair_index)); temp _tree tree;
           temp _authentication_path path_pointer)
    SEP (bytes_at Tsh (xmss_node pk_seed layer tree_address keypair_index path leaf level) v_node;
         bytes_at leaf_share leaf leaf_pointer; data_at_ Tsh (tarray tuchar 16) v_parent_node;
         data_at_ Tsh t_address v_parent; hashes_at hashes_share pk_seed hashes;
         data_at_ root_share (tarray tuchar 16) root; prefix_at tree_share layer tree_address tree;
         bytes_at path_share path path_pointer; constants_in_memory gv))%assert.
  { rewrite xmss_node_none. entailer!. }
  { rename i into level, H into inside.
    assert_PROP (isptr path_pointer) as path_is_somewhere by (unfold bytes_at at 3; entailer!).
    forward.
    assert (sibling_place : force_val (sem_binary_operation' Oadd (tptr tuchar) tuint path_pointer
          (eval_binop Omul tuint tuint (Vint (Int.repr 16)) (Vint (Int.repr level))))
        = offset_val (16 * level) path_pointer).
    { destruct path_pointer; try contradiction. simpl. f_equal. rewrite mul_repr. f_equal.
      rewrite ptrofs_of_intu_unfold, Int.unsigned_repr by rep_lia. rewrite ptrofs_mul_repr. f_equal. lia. }
    rewrite sibling_place. clear sibling_place.
    forward.
    pose proof (ancestor_range keypair_index level keypair_range ltac:(lia)) as node_range.
    pose proof (ancestor_range keypair_index (level + 1) keypair_range ltac:(lia)) as parent_range.
    forward_call (v_parent, tree, Tsh, tree_share, layer, tree_address, Int.repr (level + 1),
      Int.repr (ancestor keypair_index (level + 1))).
    { change (Int.unsigned Int.iwordsize) with 32. lia. }
    { entailer!. simpl. rewrite shifted_index by lia. reflexivity. }
    rewrite !Int.unsigned_repr by rep_lia.
    fold (parent_in_tree layer tree_address keypair_index level).
    assert (parent_length : Zlength (parent_in_tree layer tree_address keypair_index level) = 22)
      by apply pack_address_length.
    pose proof (xmss_node_length pk_seed layer tree_address keypair_index path leaf level ltac:(lia) leaf_length)
      as node_length.
    assert (sibling_length : Zlength (sibling_at path level) = 16) by (unfold sibling_at; rewrite Zlength_sublist; lia).
    rewrite (bytes_cut_in_three path_share path (16 * level) (16 * level + 16)) by lia. Intros.
    fold (sibling_at path level).
    forward_call (hashes, v_parent_node, v_parent, v_node, offset_val (16 * level) path_pointer, hashes_share, Tsh, Tsh,
      Tsh, path_share, pk_seed, parent_in_tree layer tree_address keypair_index level,
      xmss_node pk_seed layer tree_address keypair_index path leaf level, sibling_at path level,
      ancestor keypair_index level, gv).
    { change (Int.unsigned Int.iwordsize) with 32. lia. }
    { entailer!. simpl. rewrite shifted_index by lia. rewrite Int.unsigned_repr by rep_lia. reflexivity. }
    rewrite xmss_node_next by lia.
    pose proof (xmss_node_length pk_seed layer tree_address keypair_index path leaf (level + 1) ltac:(lia) leaf_length)
      as next_length.
    sep_apply (bytes_to_overwrite Tsh (xmss_node pk_seed layer tree_address keypair_index path leaf level) 16 v_node
      node_length).
    forward_call (v_node, v_parent_node, Tsh, Tsh,
      xmss_node pk_seed layer tree_address keypair_index path leaf (level + 1)).
    { rewrite next_length. entailer!. }
    { rewrite next_length. cancel. }
    sep_apply (bytes_to_overwrite Tsh (xmss_node pk_seed layer tree_address keypair_index path leaf (level + 1)) 16
      v_parent_node next_length).
    sep_apply (address_forgotten (parent_in_tree layer tree_address keypair_index level) v_parent parent_length).
    rewrite (bytes_cut_in_three path_share path (16 * level) (16 * level + 16) path_pointer) by lia.
    fold (sibling_at path level). entailer!. }
  pose proof (xmss_node_length pk_seed layer tree_address keypair_index path leaf 9 ltac:(lia) leaf_length)
    as root_length.
  forward_call (root, v_node, root_share, Tsh, xmss_node pk_seed layer tree_address keypair_index path leaf 9).
  sep_apply (bytes_to_overwrite Tsh (xmss_node pk_seed layer tree_address keypair_index path leaf 9) 16 v_node
    root_length).
  entailer!.
Qed.
