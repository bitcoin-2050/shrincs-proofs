(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The climb of the FXMSS tree in C (src/trees.h): from a leaf to the root, one level for each node of the path, as in
   the BIP. *)

Require Import VST.floyd.proofauto.
From ShrincsC Require Import library.
From ShrincsProofsC Require Import SpecificationSha256 SpecificationAddresses SpecificationHashes SpecificationStateful
  ProgramSha256 ProgramStandardLibrary ProgramStream ProgramTweakable ProgramStatelessAddresses ChainOrder ProgramChains ProgramTrees HashFacts
  BigEndian Cells VerifStream VerifDigest VerifAddresses VerifTweakable VerifChains StatefulFacts.
Local Open Scope Z_scope.

(* ---- One level ---- *)

Definition ancestor (index level : Z) : Z := index / 2 ^ level.
Definition sibling_at (path : list byte) (level : Z) : list byte := sublist (16 * level) (16 * level + 16) path.
Definition parent_address (height index level : Z) : list byte :=
  bytes_of (fxmss_tree_address (height + level + 1) (ancestor index level / 2)).
(* The two children in the order the hash takes them. *)
Definition children (index level : Z) (node sibling : list byte) : list byte :=
  in_order (ancestor index level) node sibling.

Definition slice_of_bytes (bytes : list byte) (first last : nat) : list byte := firstn (last - first) (skipn first bytes).

Lemma climbed_none : forall pk_seed height index path leaf_key, climbed pk_seed height index path leaf_key 0 = leaf_key.
Proof. intros. unfold climbed, fxmss_climb. cbn [Z.to_nat seq fold_left]. apply bytes_of_byte_values. Qed.

(* A node of the climb is a hash: its numbers are bytes. *)
Lemma climb_is_bytes : forall pk_seed height index path leaf_key count,
  byte_values (bytes_of (fxmss_climb (byte_values pk_seed) height index (byte_values path) (byte_values leaf_key) count))
  = fxmss_climb (byte_values pk_seed) height index (byte_values path) (byte_values leaf_key) count.
Proof.
  intros. induction count as [| count induction_hypothesis].
  - unfold fxmss_climb. cbn [seq fold_left]. rewrite bytes_of_byte_values. reflexivity.
  - unfold fxmss_climb in *. rewrite seq_S, fold_left_app. cbn [fold_left]. set (node := fold_left _ _ _) in *.
    rewrite <- induction_hypothesis. unfold fxmss_parent.
    assert (sibling_is_bytes : slice (byte_values path) ((0 + count) * 16) ((0 + count + 1) * 16)
        = byte_values (slice_of_bytes path ((0 + count) * 16) ((0 + count + 1) * 16)))
      by (unfold slice, slice_of_bytes; rewrite byte_values_firstn, byte_values_skipn; reflexivity).
    rewrite sibling_is_bytes, <- !byte_values_app.
    unfold fxmss_tree_address. rewrite <- byte_values_of_an_address, <- !byte_values_of_tweakable_hash.
    destruct (_ =? 0); rewrite bytes_of_byte_values; reflexivity.
Qed.

Lemma climbed_next : forall pk_seed height index path leaf_key level, 0 <= level -> 16 * level + 16 <= Zlength path ->
  tweakable_hash_bytes pk_seed (parent_address height index level)
    (children index level (climbed pk_seed height index path leaf_key level) (sibling_at path level))
  = climbed pk_seed height index path leaf_key (level + 1).
Proof.
  intros pk_seed height index path leaf_key level nonnegative inside.
  unfold climbed at 2. replace (Z.to_nat (level + 1)) with (S (Z.to_nat level)) by lia.
  unfold fxmss_climb. rewrite seq_S, fold_left_app. cbn [fold_left Nat.add].
  change (fold_left _ (seq 0 (Z.to_nat level)) (byte_values leaf_key))
    with (fxmss_climb (byte_values pk_seed) height index (byte_values path) (byte_values leaf_key) (Z.to_nat level)).
  unfold fxmss_parent. rewrite Z2Nat.id by lia. fold (ancestor index level).
  assert (sibling_values : slice (byte_values path) (Z.to_nat level * 16) ((Z.to_nat level + 1) * 16)
      = byte_values (sibling_at path level)).
  { unfold slice, sibling_at, sublist. rewrite byte_values_skipn, byte_values_firstn, skipn_firstn_comm.
    f_equal; [lia |]. f_equal. lia. }
  rewrite sibling_values. unfold tweakable_hash_bytes, parent_address, children, in_order, climbed.
  unfold fxmss_tree_address at 1. rewrite byte_values_of_an_address. fold (fxmss_tree_address (height + level + 1) (ancestor index level / 2)).
  destruct (ancestor index level mod 2 =? 0); rewrite byte_values_app, climb_is_bytes; reflexivity.
Qed.

Lemma climbed_length : forall pk_seed height index path leaf_key level, 0 <= level -> 16 * level <= Zlength path ->
  Zlength leaf_key = 16 -> Zlength (climbed pk_seed height index path leaf_key level) = 16.
Proof.
  intros pk_seed height index path leaf_key level nonnegative inside key_length.
  destruct (Z.eq_dec level 0) as [none | some]; [subst level; rewrite climbed_none; exact key_length |].
  replace level with (level - 1 + 1) by lia. rewrite <- climbed_next by lia. apply tweakable_hash_length.
Qed.

(* ---- The climb ---- *)

Lemma body_fxmss_root_from_leaf : semax_body Vprog Gprog f_shrincs_fxmss_root_from_leaf fxmss_root_from_leaf_spec.
Proof.
  start_function. rename H into key_length, H0 into height_low, H1 into levels_low, H2 into fits, H3 into index_range,
    H4 into path_length.
  forward_call (v_node, key_pointer, Tsh, key_share, leaf_key).
  { rewrite key_length. entailer!. }
  { rewrite key_length. cancel. }
  unfold leaf_at. forward. forward.
  change (2 ^ 32) with 4294967296 in index_range. rewrite Int.unsigned_repr by rep_lia.
  forward.
  { entailer!. rep_lia. }
  fold (leaf_at leaf_share height index leaf).
  forward_for_simple_bound levels (EX level : Z,
    PROP ()
    LOCAL (temp _ancestor_index (Vlong (Int64.repr (ancestor index level)));
           temp _parent_height (Vint (Int.repr (height + level))); lvar _parent_node (tarray tuchar 16) v_parent_node;
           lvar _parent t_address v_parent; lvar _parent_prefix t_address_prefix v_parent_prefix;
           lvar _node (tarray tuchar 16) v_node; gvars gv; temp _hashes hashes; temp _root root; temp _leaf leaf;
           temp _authentication_path path_pointer; temp _path_length (Vlong (Int64.repr levels)))
    SEP (bytes_at Tsh (climbed pk_seed height index path leaf_key level) v_node; bytes_at key_share leaf_key key_pointer;
         data_at_ Tsh (tarray tuchar 16) v_parent_node; data_at_ Tsh t_address v_parent;
         data_at_ Tsh t_address_prefix v_parent_prefix; hashes_at hashes_share pk_seed hashes;
         data_at_ root_share (tarray tuchar 16) root; leaf_at leaf_share height index leaf;
         bytes_at path_share path path_pointer; constants_in_memory gv))%assert.
  { rewrite climbed_none. unfold ancestor. rewrite Z.div_1_r, Z.add_0_r. entailer!. }
  { rename i into level, H into inside.
    assert (ancestor_range : 0 <= ancestor index level < 4294967296).
    { unfold ancestor. split; [apply Z.div_pos; [lia | apply Z.pow_pos_nonneg; lia] |].
      apply Z.div_lt_upper_bound; [apply Z.pow_pos_nonneg; lia |].
      assert (1 <= 2 ^ level) by (apply (Z.pow_le_mono_r 2 0 level); lia). nia. }
    assert_PROP (isptr path_pointer) as path_is_somewhere by (unfold bytes_at at 3; entailer!).
    forward.
    assert (sibling_place : force_val (sem_binary_operation' Oadd (tptr tuchar) tulong path_pointer
          (eval_binop Omul tuint tulong (Vint (Int.repr 16)) (Vlong (Int64.repr level))))
        = offset_val (16 * level) path_pointer).
    { destruct path_pointer; try contradiction. simpl. f_equal. rewrite mul64_repr. f_equal.
      change (Int.unsigned (Int.repr 16)) with 16. rewrite ptrofs_of_int64_int64_repr by reflexivity.
      rewrite ptrofs_mul_repr. f_equal. lia. }
    rewrite sibling_place. clear sibling_place.
    forward. forward. forward.
    assert (height_there : Int.zero_ext 8 (Int.zero_ext 8 (Int.add (Int.repr (height + level)) (Int.repr 1)))
        = Int.repr (height + level + 1)).
    { rewrite Int.zero_ext_idem, add_repr by lia. apply zero_ext_inrange. simpl. rewrite Int.unsigned_repr by rep_lia. rep_lia. }
    assert (half : Int64.shru (Int64.repr (ancestor index level)) (Int64.repr (Int.unsigned (Int.repr 1)))
        = Int64.repr (ancestor index level / 2)).
    { rewrite Int64.shru_div_two_p. change (Int64.unsigned (Int64.repr (Int.unsigned (Int.repr 1)))) with 1.
      change (two_p 1) with 2. rewrite Int64.unsigned_repr by rep_lia. reflexivity. }
    assert (half_low : 0 <= ancestor index level / 2 < 2 ^ 64)
      by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    rewrite height_there, half.
    fold (prefix_at Tsh (height + level + 1) (ancestor index level / 2) v_parent_prefix).
    forward_call (v_parent, v_parent_prefix, Tsh, Tsh, height + level + 1, ancestor index level / 2).
    change (bytes_of (fxmss_tree_address (height + level + 1) (ancestor index level / 2)))
      with (parent_address height index level).
    assert (parent_length : Zlength (parent_address height index level) = 22) by apply pack_address_length.
    pose proof (climbed_length pk_seed height index path leaf_key level ltac:(lia) ltac:(lia) key_length) as node_length.
    assert (sibling_length : Zlength (sibling_at path level) = 16) by (unfold sibling_at; rewrite Zlength_sublist; lia).
    rewrite (bytes_cut_in_three path_share path (16 * level) (16 * level + 16)) by lia. Intros.
    fold (sibling_at path level).
    pose proof (climbed_next pk_seed height index path leaf_key level ltac:(lia) ltac:(lia)) as one_level.
    unfold children in one_level.
    forward_call (hashes, v_parent_node, v_parent, v_node, offset_val (16 * level) path_pointer, hashes_share, Tsh, Tsh, Tsh,
      path_share, pk_seed, parent_address height index level, climbed pk_seed height index path leaf_key level,
      sibling_at path level, ancestor index level, gv).
    rewrite one_level.
    assert (path_again : bytes_at path_share (sublist 0 (16 * level) path) path_pointer
        * bytes_at path_share (sibling_at path level) (offset_val (16 * level) path_pointer)
        * bytes_at path_share (sublist (16 * level + 16) (Zlength path) path) (offset_val (16 * level + 16) path_pointer)
        |-- bytes_at path_share path path_pointer)
      by (rewrite (bytes_cut_in_three path_share path (16 * level) (16 * level + 16)) by lia; apply derives_refl).
    sep_apply path_again. clear path_again.
    pose proof (climbed_length pk_seed height index path leaf_key (level + 1) ltac:(lia) ltac:(lia) key_length) as next_length.
    sep_apply (bytes_to_overwrite Tsh (climbed pk_seed height index path leaf_key level) 16 v_node node_length).
    forward_call (v_node, v_parent_node, Tsh, Tsh, climbed pk_seed height index path leaf_key (level + 1)).
    { rewrite next_length. entailer!. }
    { rewrite next_length. cancel. }
    forward. rewrite half, add_repr.
    sep_apply (bytes_to_overwrite Tsh (climbed pk_seed height index path leaf_key (level + 1)) 16 v_parent_node next_length).
    sep_apply (address_forgotten (parent_address height index level) v_parent parent_length).
    unfold prefix_at. sep_apply (data_at_data_at_ Tsh t_address_prefix
      (Vint (Int.repr (height + level + 1)), Vlong (Int64.repr (ancestor index level / 2))) v_parent_prefix).
    assert (next_ancestor : ancestor index (level + 1) = ancestor index level / 2).
    { unfold ancestor. rewrite Z.pow_add_r, Z.div_div by (apply Z.pow_pos_nonneg || lia; lia). reflexivity. }
    rewrite next_ancestor. replace (height + (level + 1)) with (height + level + 1) by lia. entailer!. }
  pose proof (climbed_length pk_seed height index path leaf_key levels ltac:(lia) ltac:(lia) key_length) as root_length.
  forward_call (root, v_node, root_share, Tsh, climbed pk_seed height index path leaf_key levels).
  { rewrite root_length. entailer!. }
  { rewrite root_length. cancel. }
  sep_apply (bytes_to_overwrite Tsh (climbed pk_seed height index path leaf_key levels) 16 v_node root_length).
  entailer!.
Qed.
