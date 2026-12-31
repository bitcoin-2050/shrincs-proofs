(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* FORS in C (src/trees.h): ten trees climb side by side, one level at a time, and the key their roots give is the one
   of the BIP. *)

Require Import VST.floyd.proofauto.
From ShrincsC Require Import library.
From ShrincsProofsC Require Import SpecificationBase2b SpecificationIndexes SpecificationSha256 SpecificationAddresses
  SpecificationHashes SpecificationStateful SpecificationStateless ProgramIndexes ProgramSha256 ProgramStandardLibrary
  ProgramStream ProgramTweakable ProgramStatelessAddresses ChainOrder ProgramChains ProgramFors ProgramProved HashFacts
  BigEndian Cells VerifStream VerifDigest VerifAddresses VerifTweakable VerifChains StatefulFacts.
Local Open Scope Z_scope.

(* ---- The leaves ---- *)

Definition fors_index (digest : list byte) (tree : Z) : nat :=
  nth (Z.to_nat tree) (base2b (byte_values digest) 13 10) 0%nat.

Lemma fors_index_low : forall digest tree, 0 <= tree < 10 -> 0 <= Z.of_nat (fors_index digest tree) < 8192.
Proof.
  intros digest tree inside. split; [lia |]. unfold fors_index.
  assert (member : In (nth (Z.to_nat tree) (base2b (byte_values digest) 13 10) 0%nat) (base2b (byte_values digest) 13 10))
    by (apply nth_In; rewrite base2b_length; lia).
  unfold base2b in member at 2. apply in_map_iff in member. destruct member as (place & is_value & _).
  rewrite <- is_value. pose proof (bits_value_lt (byte_values digest) (place * 13) 13) as low.
  change (2 ^ 13)%nat with (Z.to_nat 8192) in low. lia.
Qed.

Lemma fors_leaf_low : forall digest tree, 0 <= tree < 10 -> 0 <= fors_leaf digest tree < 81920.
Proof.
  intros digest tree inside. pose proof (fors_index_low digest tree inside) as low. unfold fors_leaf.
  fold (fors_index digest tree). change (2 ^ 13) with 8192. lia.
Qed.

Lemma stored_index : forall (default : Inhabitant val) digest tree, 0 <= tree < 10 ->
  Znth tree (stored (base2b (byte_values digest) 13 10)) = Vint (Int.repr (Z.of_nat (fors_index digest tree))).
Proof.
  intros default digest tree inside. unfold stored.
  assert (count : Zlength (base2b (byte_values digest) 13 10) = 10) by (rewrite Zlength_correct, base2b_length; reflexivity).
  rewrite Znth_map by lia. unfold fors_index. rewrite <- nth_Znth by lia. reflexivity.
Qed.

(* The leaves while they are written: the first `done` are there. *)
Definition leaf_value (digest : list byte) (tree : Z) : val := Vint (Int.repr (fors_leaf digest tree)).
Definition leaves_written (digest : list byte) (done : Z) : list val :=
  map (leaf_value digest) (upto done) ++ Zrepeat Vundef (10 - done).

Lemma leaves_written_next : forall digest done, 0 <= done < 10 ->
  upd_Znth done (leaves_written digest done) (leaf_value digest done) = leaves_written digest (done + 1).
Proof.
  intros digest done inside. unfold leaves_written. rewrite upto_next, map_app by lia. cbn [map].
  assert (written : Zlength (map (leaf_value digest) (upto done)) = done) by (rewrite Zlength_map, upto_length; lia).
  rewrite upd_Znth_app2 by (rewrite written, Zlength_Zrepeat; lia). rewrite written, Z.sub_diag.
  replace (10 - done) with (1 + (10 - (done + 1))) by lia. rewrite <- Zrepeat_app by lia.
  change (Zrepeat Vundef 1) with [Vundef]. rewrite upd_Znth_app1 by (rewrite Zlength_cons, Zlength_nil; lia).
  rewrite <- app_assoc. reflexivity.
Qed.

Lemma body_fors_leaf_indexes : semax_body Vprog fors_counts_on f_shrincs_fors_leaf_indexes fors_leaf_indexes_spec.
Proof.
  start_function. rename H into digest_length.
  unfold bytes_at.
  forward_call (v_in_tree_indexes, digest_pointer, Tsh, digest_share, 10, digest, 13).
  { entailer!. rewrite digest_length. reflexivity. }
  fold (bytes_at digest_share digest digest_pointer).
  change (Z.to_nat 13) with 13%nat. change (Z.to_nat 10) with 10%nat.
  (* The indexes are known by their places: nothing has to compute them. *)
  pose proof (fun default tree => stored_index default digest tree) as indexes_are.
  set (indexes := stored (base2b (byte_values digest) 13 10)) in *. clearbody indexes.
  forward_for_simple_bound 10 (EX done : Z,
    PROP ()
    LOCAL (lvar _in_tree_indexes (tarray tushort 10) v_in_tree_indexes; temp _leaf_indexes leaves;
           temp _message_digest digest_pointer)
    SEP (data_at Tsh (tarray tushort 10) indexes v_in_tree_indexes;
         bytes_at digest_share digest digest_pointer;
         data_at leaves_share (tarray tuint 10) (leaves_written digest done) leaves))%assert.
  { entailer!. }
  { rename i into tree, H into inside. pose proof (fors_index_low digest tree inside) as low.
    forward.
    { entailer!. rewrite (indexes_are _ _ inside). simpl. rewrite Int.unsigned_repr by rep_lia. rep_lia. }
    rewrite (indexes_are _ _ inside).
    forward.
    assert (leaf_is : Int.add (Int.shl (Int.repr tree) (Int.repr 13)) (Int.repr (Z.of_nat (fors_index digest tree)))
        = Int.repr (fors_leaf digest tree)).
    { rewrite Int.shl_mul_two_p. change (two_p (Int.unsigned (Int.repr 13))) with 8192.
      rewrite mul_repr, add_repr. reflexivity. }
    rewrite leaf_is. fold (leaf_value digest tree). rewrite leaves_written_next by exact inside. entailer!. }
  unfold leaves_written. change (Zrepeat Vundef (10 - 10)) with (@nil val). rewrite app_nil_r.
  unfold fors_leaves_at, leaf_value. entailer!.
Qed.

(* ---- One level of the ten trees ---- *)

Lemma fors_node_length : forall key levels tree, Zlength (fors_node key levels tree) = 16.
Proof. intros. destruct levels; apply tweakable_hash_length. Qed.

Lemma fors_value_length : forall key tree place, good_fors_key key -> 0 <= tree < 10 -> 0 <= place < 14 ->
  Zlength (fors_value (key_signature key) tree place) = 16.
Proof.
  intros key tree place good tree_inside place_inside. destruct good as (_ & _ & _ & _ & _ & signature_length).
  unfold fors_value. rewrite Zlength_sublist; lia.
Qed.

Lemma fors_address_length : forall key levels tree, Zlength (fors_address key levels tree) = 22.
Proof. intros. apply pack_address_length. Qed.

Lemma in_order_length : forall node_index node sibling, Zlength node = 16 -> Zlength sibling = 16 ->
  Zlength (in_order node_index node sibling) = 32.
Proof. intros. unfold in_order. destruct (_ =? 0); rewrite Zlength_app; lia. Qed.

Lemma fors_nodes_whole : forall key levels, Forall (fun node => Zlength node = 16) (fors_nodes key levels).
Proof. intros. unfold fors_nodes. apply Forall_map, Forall_forall. intros tree _. apply fors_node_length. Qed.

Lemma fors_nodes_count : forall key levels, Zlength (fors_nodes key levels) = 10.
Proof. reflexivity. Qed.

Lemma Znth_fors_nodes : forall (default : Inhabitant (list byte)) key levels tree, 0 <= tree < 10 ->
  Znth tree (fors_nodes key levels) = fors_node key (Z.to_nat levels) tree.
Proof.
  intros default key levels tree inside. unfold fors_nodes. rewrite Znth_map by exact inside.
  rewrite Znth_upto by lia. reflexivity.
Qed.

Lemma fors_block_length : forall key level tree, good_fors_key key -> 0 <= level < 13 -> 0 <= tree < 10 ->
  Zlength (fors_block key level tree) = 64.
Proof.
  intros key level tree good level_inside inside. unfold fors_block. apply padded_tail_length.
  rewrite Zlength_app, fors_address_length, in_order_length by (apply fors_node_length || apply fors_value_length; (assumption || lia)).
  lia.
Qed.

(* Pieces of 64 bytes: the first `done` take 64 * done bytes. *)
Lemma blocks_so_far : forall (block : Z -> list byte) done, 0 <= done ->
  (forall tree, 0 <= tree < done -> Zlength (block tree) = 64) -> Zlength (concat (map block (upto done))) = 64 * done.
Proof.
  intros block done nonnegative whole. rewrite (concat_of_same_size _ 64).
  - rewrite Zlength_map, upto_length by lia. reflexivity.
  - apply Forall_map, Forall_forall. intros tree member. apply in_upto in member. apply whole, member.
Qed.

Lemma one_more_block : forall (block : Z -> list byte) tree pointer, 0 <= tree ->
  (forall other, 0 <= other < tree -> Zlength (block other) = 64) ->
  bytes_at Tsh (concat (map block (upto tree))) pointer * bytes_at Tsh (block tree) (offset_val (64 * tree) pointer)
  |-- bytes_at Tsh (concat (map block (upto (tree + 1)))) pointer.
Proof.
  intros block tree pointer nonnegative whole. rewrite upto_next, map_app, concat_app by lia. cbn [map].
  rewrite concat_of_one. apply bytes_joined, blocks_so_far; assumption.
Qed.

(* A range of the signature, given back to the rest. *)
Lemma range_put_back : forall memory_share bytes first last pointer, 0 <= first <= last -> last <= Zlength bytes ->
  bytes_at memory_share (sublist 0 first bytes) pointer
  * bytes_at memory_share (sublist first last bytes) (offset_val first pointer)
  * bytes_at memory_share (sublist last (Zlength bytes) bytes) (offset_val last pointer)
  |-- bytes_at memory_share bytes pointer.
Proof.
  intros memory_share bytes first last pointer ordered inside.
  rewrite (bytes_cut_in_three memory_share bytes first last pointer ordered inside). apply derives_refl.
Qed.

(* The last bit of an index of 32 bits says the side of its node. *)
Lemma side_of_a_node : forall index, Int.and (Int.repr index) (Int.repr 1) = Int.repr (index mod 2).
Proof.
  intros index. rewrite and_repr. f_equal. change 1 with (Z.ones 1). rewrite Z.land_ones by lia. reflexivity.
Qed.

Lemma body_fors_parent_blocks : semax_body Vprog fors_counts_on f_shrincs_fors_parent_blocks fors_parent_blocks_spec.
Proof.
  start_function. rename H into good, H0 into level_inside.
  pose proof good as (layer_range & tree_range & pair_range & seed_length & digest_length & signature_length).
  sep_apply (nothing_written Tsh 640 blocks ltac:(lia)).
  assert_PROP (isptr signature_pointer /\ isptr blocks /\ isptr nodes) as somewhere by (unfold bytes_at; entailer!).
  destruct somewhere as (signature_somewhere & blocks_somewhere & nodes_somewhere).
  forward_for_simple_bound 10 (EX done : Z,
    PROP ()
    LOCAL (lvar _parent t_address v_parent; temp _blocks blocks; temp _nodes nodes; temp _trees trees;
           temp _leaf_indexes leaves; temp _level (Vint (Int.repr level)); temp _tree prefix;
           temp _keypair_index (Vint (Int.repr (key_pair key))))
    SEP (data_at_ Tsh t_address v_parent; bytes_at Tsh (concat (map (fors_block key level) (upto done))) blocks;
         data_at_ Tsh (tarray tuchar (640 - 64 * done)) (offset_val (64 * done) blocks);
         bytes_at Tsh (concat (fors_nodes key level)) nodes; fors_trees_at trees_share signature_pointer trees;
         fors_leaves_at Tsh (key_digest key) leaves; prefix_at prefix_share (key_layer key) (key_tree key) prefix;
         bytes_at signature_share (key_signature key) signature_pointer))%assert.
  { entailer!. }
  { rename i into tree, H into inside. pose proof (fors_leaf_low (key_digest key) tree inside) as leaf_low.
    unfold fors_leaves_at. forward.
    rewrite Znth_upto by lia. fold (fors_leaves_at Tsh (key_digest key) leaves).
    set (node_index := fors_leaf (key_digest key) tree / 2 ^ level).
    assert (powers : 1 <= 2 ^ level) by (apply (Z.pow_le_mono_r 2 0 level); lia).
    assert (node_low : 0 <= node_index < 81920).
    { unfold node_index. split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; nia]. }
    forward.
    { entailer!. change (Int.unsigned Int.iwordsize) with 32. lia. }
    assert (node_is : Int.shru (Int.repr (fors_leaf (key_digest key) tree)) (Int.repr level) = Int.repr node_index).
    { rewrite Int.shru_div_two_p, !Int.unsigned_repr, two_p_correct by rep_lia. reflexivity. }
    rewrite node_is. clear node_is.
    assert (half_is : Int.shru (Int.repr node_index) (Int.repr 1) = Int.repr (node_index / 2)).
    { rewrite Int.shru_div_two_p, !Int.unsigned_repr by rep_lia. reflexivity. }
    assert (half_low : 0 <= node_index / 2 < 81920) by (split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia).
    forward_call (v_parent, prefix, Tsh, prefix_share, key_layer key, key_tree key, Int.repr (key_pair key),
      Int.repr (level + 1), Int.repr (node_index / 2)).
    { entailer!. simpl. rewrite half_is. reflexivity. }
    rewrite !Int.unsigned_repr by rep_lia.
    assert (parent_is : bytes_of (fors_tree_address (key_layer key) (key_tree key) (key_pair key) (level + 1) (node_index / 2))
        = fors_address key (level + 1) tree).
    { unfold fors_address, node_index. rewrite Z.div_div, Z.pow_add_r by lia. reflexivity. }
    rewrite parent_is. clear parent_is.
    unfold fors_trees_at, fors_pointers. forward.
    rewrite Znth_upto by lia.
    fold (fors_pointers signature_pointer). fold (fors_trees_at trees_share signature_pointer trees).
    forward.
    assert (sibling_place : force_val (sem_binary_operation' Oadd (tptr tuchar) tuint
          (offset_val (224 * tree + 16) signature_pointer) (eval_binop Omul tuint tuint (Vint (Int.repr 16)) (Vint (Int.repr level))))
        = offset_val (224 * tree + 16 * (level + 1)) signature_pointer).
    { destruct signature_pointer; try contradiction. simpl. unfold sem_add_ptr_int. simpl. f_equal.
      unfold Ptrofs.of_intu, Ptrofs.of_int. rewrite mul_repr, Int.unsigned_repr by rep_lia.
      rewrite ptrofs_mul_repr, Ptrofs.add_assoc, ptrofs_add_repr. do 2 f_equal. lia. }
    rewrite sibling_place. clear sibling_place.
    set (sibling := fors_value (key_signature key) tree (level + 1)).
    set (node := fors_node key (Z.to_nat level) tree).
    pose proof (fors_value_length key tree (level + 1) good inside ltac:(lia)) as sibling_length. fold sibling in sibling_length.
    pose proof (fors_node_length key (Z.to_nat level) tree) as node_length. fold node in node_length.
    pose proof (fors_address_length key (level + 1) tree) as address_length.
    (* The room of this block, the node of this tree, its sibling: each apart from the rest. *)
    rewrite (next_cells Tsh 64 640 (64 * tree) blocks) by lia.
    sep_apply (piece_of_pieces_aside Tsh (fors_nodes key level) 16 tree (Znth tree (fors_nodes key level)) nodes
      (fors_nodes_whole key level) ltac:(rewrite fors_nodes_count; lia)
      ltac:(rewrite Znth_fors_nodes by lia; exact node_length)).
    rewrite element_put_back by (rewrite fors_nodes_count; lia). rewrite Znth_fors_nodes by lia. fold node.
    rewrite (bytes_cut_in_three signature_share (key_signature key) (224 * tree + 16 * (level + 1))
      (224 * tree + 16 * (level + 1) + 16)) by lia.
    fold (fors_value (key_signature key) tree (level + 1)). fold sibling. Intros.
    (* What the two branches leave, once the block is written. *)
    pose proof (one_more_block (fors_block key level) tree blocks ltac:(lia)
      (fun other other_inside => fors_block_length key level other good level_inside ltac:(lia))) as blocks_again.
    pose proof (range_put_back signature_share (key_signature key) (224 * tree + 16 * (level + 1))
      (224 * tree + 16 * (level + 1) + 16) signature_pointer ltac:(lia) ltac:(lia)) as signature_again.
    fold (fors_value (key_signature key) tree (level + 1)) in signature_again. fold sibling in signature_again.
    pose proof (Z.mod_pos_bound node_index 2 ltac:(lia)) as parity_range.
    assert (block_is : fors_block key level tree = padded_tail (fors_address key (level + 1) tree ++ in_order node_index node sibling))
      by reflexivity.
    forward_if.
    - rewrite side_of_a_node in H. assert (even_index : node_index mod 2 = 0)
        by (apply (f_equal Int.unsigned) in H; rewrite Int.unsigned_repr in H by rep_lia; exact H).
      assert (ordered : in_order node_index node sibling = node ++ sibling) by (unfold in_order; rewrite even_index; reflexivity).
      forward_call (offset_val (64 * tree) blocks, v_parent, offset_val (16 * tree) nodes,
        offset_val (224 * tree + 16 * (level + 1)) signature_pointer, Tsh, Tsh, Tsh, signature_share,
        fors_address key (level + 1) tree, node, sibling).
      rewrite <- ordered, <- block_is.
      sep_apply (modus_ponens_wand (bytes_at Tsh node (offset_val (16 * tree) nodes))).
      sep_apply blocks_again. sep_apply signature_again.
      sep_apply (address_forgotten (fors_address key (level + 1) tree) v_parent address_length).
      replace (64 * (tree + 1)) with (64 * tree + 64) by lia. entailer!.
    - rewrite side_of_a_node in H. assert (odd_index : node_index mod 2 <> 0)
        by (intros even_index; apply H; rewrite even_index; reflexivity).
      assert (ordered : in_order node_index node sibling = sibling ++ node)
        by (unfold in_order; destruct (Z.eqb_spec (node_index mod 2) 0); [contradiction | reflexivity]).
      forward_call (offset_val (64 * tree) blocks, v_parent, offset_val (224 * tree + 16 * (level + 1)) signature_pointer,
        offset_val (16 * tree) nodes, Tsh, Tsh, signature_share, Tsh, fors_address key (level + 1) tree, sibling, node).
      rewrite <- ordered, <- block_is.
      sep_apply (modus_ponens_wand (bytes_at Tsh node (offset_val (16 * tree) nodes))).
      sep_apply blocks_again. sep_apply signature_again.
      sep_apply (address_forgotten (fors_address key (level + 1) tree) v_parent address_length).
      replace (64 * (tree + 1)) with (64 * tree + 64) by lia. entailer!. }
  sep_apply (everything_written Tsh 640 (64 * 10) blocks eq_refl). entailer!.
Qed.

(* ---- The nodes of the climb are those of the BIP ---- *)

Lemma leaf_blocks_hashed : forall key tree, good_fors_key key -> 0 <= tree < 10 ->
  block_hash (seeded_state (key_seed key)) (padded_tail (fors_address key 0 tree ++ fors_value (key_signature key) tree 0))
  = fors_node key 0 tree.
Proof.
  intros key tree good inside. pose proof good as (_ & _ & _ & seed_length & _).
  rewrite tweakable_hash_of_a_block; [reflexivity | exact seed_length | apply fors_address_length |].
  rewrite fors_value_length by (assumption || lia). lia.
Qed.

Lemma parent_blocks_hashed : forall key level tree, good_fors_key key -> 0 <= level < 13 -> 0 <= tree < 10 ->
  block_hash (seeded_state (key_seed key)) (fors_block key level tree) = fors_node key (Z.to_nat (level + 1)) tree.
Proof.
  intros key level tree good level_inside inside. pose proof good as (_ & _ & _ & seed_length & _).
  unfold fors_block. rewrite tweakable_hash_of_a_block; [| exact seed_length | apply fors_address_length |].
  - replace (Z.to_nat (level + 1)) with (S (Z.to_nat level)) by lia. cbn [fors_node]. rewrite Z2Nat.id by lia. reflexivity.
  - rewrite in_order_length by (apply fors_node_length || apply fors_value_length; (assumption || lia)). lia.
Qed.

(* A value of the signature, as the BIP cuts it: the signature of a tree, then the value at its place. *)
Lemma fors_value_of_the_bip : forall signature (tree place : nat), (place < 14)%nat ->
  value_at (slice (byte_values signature) (tree * fors_tree_signature_size) ((tree + 1) * fors_tree_signature_size)) place
  = byte_values (fors_value signature (Z.of_nat tree) (Z.of_nat place)).
Proof.
  intros signature tree place place_inside. unfold value_at, slice, fors_value, sublist, fors_tree_signature_size.
  rewrite <- byte_values_skipn, <- byte_values_firstn, <- byte_values_skipn, <- byte_values_firstn. f_equal.
  rewrite !skipn_firstn_comm, skipn_skipn, firstn_firstn by lia. f_equal; [lia |]. f_equal. lia.
Qed.

Lemma byte_values_in_order : forall node_index node sibling,
  byte_values (in_order node_index node sibling) = ordered_children node_index (byte_values node) (byte_values sibling).
Proof. intros. unfold in_order, ordered_children. destruct (_ =? 0); apply byte_values_app. Qed.

(* After `levels` levels, the node of a tree is the one of the BIP. *)
Lemma fors_climb_of_the_bip : forall key (tree levels : nat), (levels <= 13)%nat ->
  let index := fors_leaf (key_digest key) (Z.of_nat tree) in
  let tree_signature := slice (byte_values (key_signature key)) (tree * fors_tree_signature_size)
    ((tree + 1) * fors_tree_signature_size) in
  fold_left (fun node level =>
    let height := Z.of_nat level in
    tweakable_hash (byte_values (key_seed key))
      (fors_tree_address (key_layer key) (key_tree key) (key_pair key) (height + 1) (index / 2 ^ (height + 1)))
      (ordered_children (index / 2 ^ height) node (value_at tree_signature (level + 1)))) (seq 0 levels)
    (tweakable_hash (byte_values (key_seed key))
      (fors_tree_address (key_layer key) (key_tree key) (key_pair key) 0 index) (value_at tree_signature 0))
  = byte_values (fors_node key levels (Z.of_nat tree)).
Proof.
  intros key tree levels few index tree_signature. induction levels as [| levels induction_hypothesis].
  - cbn [seq fold_left fors_node]. unfold tree_signature. rewrite fors_value_of_the_bip by lia.
    rewrite byte_values_of_tweakable_hash. unfold fors_address. rewrite Z.div_1_r. unfold fors_tree_address. rewrite byte_values_of_an_address. reflexivity.
  - rewrite seq_S, fold_left_app, induction_hypothesis by lia. cbn [fold_left Nat.add fors_node].
    unfold tree_signature. rewrite fors_value_of_the_bip by lia.
    rewrite byte_values_of_tweakable_hash, byte_values_in_order.
    unfold fors_address, fors_tree_address. rewrite byte_values_of_an_address. rewrite Nat2Z.inj_add. reflexivity.
Qed.

(* The key the ten roots give. *)
Lemma fors_key_reached : forall key,
  tweakable_hash_bytes (key_seed key) (bytes_of (fors_roots_address (key_layer key) (key_tree key) (key_pair key)))
    (concat (fors_nodes key 13)) = fors_public_key key.
Proof.
  intros key. unfold tweakable_hash_bytes, fors_public_key, fors_public_key_from_signature. f_equal.
  unfold fors_roots_address at 1. rewrite byte_values_of_an_address. f_equal.
  rewrite byte_values_concat. f_equal. unfold fors_nodes, upto. rewrite !map_map. apply map_ext_in. intros tree member.
  unfold fors_tree_root.
  pose proof (fors_climb_of_the_bip key tree 13 ltac:(lia)) as climb. cbv zeta in climb.
  change (Z.to_nat 13) with 13%nat. rewrite <- climb. unfold fors_leaf. rewrite Nat2Z.id. reflexivity.
Qed.

(* ---- The public key ---- *)

Definition fors_leaf_block (key : fors_key) (tree : Z) : list byte :=
  padded_tail (fors_address key 0 tree ++ fors_value (key_signature key) tree 0).

Lemma fors_leaf_block_length : forall key tree, good_fors_key key -> 0 <= tree < 10 ->
  Zlength (fors_leaf_block key tree) = 64.
Proof.
  intros key tree good inside. unfold fors_leaf_block. apply padded_tail_length.
  rewrite Zlength_app, fors_address_length, fors_value_length by (assumption || lia). lia.
Qed.

(* Ten blocks, given to the hash of many blocks. *)
Lemma ten_blocks_whole : forall (block : Z -> list byte), (forall tree, 0 <= tree < 10 -> Zlength (block tree) = 64) ->
  Forall whole_block (map block (upto 10)).
Proof.
  intros block whole. apply Forall_map, Forall_forall. intros tree member. apply in_upto in member. apply whole, member.
Qed.

Lemma ten_blocks_count : forall (block : Z -> list byte), Zlength (map block (upto 10)) = 10.
Proof. intros. rewrite Zlength_map. apply upto_length. lia. Qed.

Lemma leaves_hashed : forall key, good_fors_key key ->
  map (block_hash (seeded_state (key_seed key))) (map (fors_leaf_block key) (upto 10)) = fors_nodes key 0.
Proof.
  intros key good. rewrite map_map. apply map_ext_in. intros tree member. apply in_upto in member.
  apply leaf_blocks_hashed; assumption.
Qed.

Lemma parents_hashed : forall key level, good_fors_key key -> 0 <= level < 13 ->
  map (block_hash (seeded_state (key_seed key))) (map (fors_block key level) (upto 10)) = fors_nodes key (level + 1).
Proof.
  intros key level good inside. rewrite map_map. apply map_ext_in. intros tree member. apply in_upto in member.
  apply parent_blocks_hashed; assumption.
Qed.

Lemma fors_nodes_length : forall key levels, Zlength (concat (fors_nodes key levels)) = 160.
Proof. intros. rewrite (concat_of_same_size _ 16 (fors_nodes_whole key levels)), fors_nodes_count. reflexivity. Qed.

(* From here on the ten trees are known by these facts: nothing has to compute them. *)
Opaque upto fors_nodes.

Lemma body_fors_public_key_in_tree : semax_body Vprog fors_counts_on f_shrincs_fors_public_key_in_tree
  fors_public_key_in_tree_spec.
Proof.
  start_function. rename H into good.
  pose proof good as (layer_range & tree_range & pair_range & seed_length & digest_length & signature_length).
  forward_call (v_leaf_indexes, digest_pointer, Tsh, digest_share, key_digest key).
  change (data_at_ Tsh (tarray (Tstruct _shrincs_block noattr) 10) v_blocks) with (data_at_ Tsh (tarray t_block 10) v_blocks).
  change (data_at_ Tsh (tarray (Tstruct _shrincs_hash_value noattr) 10) v_nodes)
    with (data_at_ Tsh (tarray t_hash_value 10) v_nodes).
  change (data_at_ Tsh (Tstruct _shrincs_address noattr) v_leaf_address) with (data_at_ Tsh t_address v_leaf_address).
  change (data_at_ Tsh (Tstruct _shrincs_address noattr) v_roots_address) with (data_at_ Tsh t_address v_roots_address).
  assert_PROP (field_compatible (tarray t_block 10) [] v_blocks) as blocks_fit by entailer!.
  assert_PROP (field_compatible (tarray t_hash_value 10) [] v_nodes) as nodes_fit by entailer!.
  rewrite (cells_of_an_object Tsh (tarray t_block 10) 640) by (reflexivity || lia || assumption).
  rewrite (cells_of_an_object Tsh (tarray t_hash_value 10) 160) by (reflexivity || lia || assumption).
  assert_PROP (isptr signature_pointer) as signature_somewhere by (unfold bytes_at; entailer!).
  (* The ten blocks of the leaves. *)
  sep_apply (nothing_written Tsh 640 v_blocks ltac:(lia)).
  forward_for_simple_bound 10 (EX done : Z,
    PROP ()
    LOCAL (lvar _roots_address t_address v_roots_address; lvar _nodes (tarray t_hash_value 10) v_nodes;
           lvar _leaf_address t_address v_leaf_address; lvar _blocks (tarray t_block 10) v_blocks;
           lvar _leaf_indexes (tarray tuint 10) v_leaf_indexes; gvars gv; temp _hashes hashes; temp _public_key public_key;
           temp _trees trees; temp _message_digest digest_pointer; temp _tree prefix;
           temp _keypair_index (Vint (Int.repr (key_pair key))))
    SEP (bytes_at Tsh (concat (map (fors_leaf_block key) (upto done))) v_blocks;
         data_at_ Tsh (tarray tuchar (640 - 64 * done)) (offset_val (64 * done) v_blocks);
         fors_leaves_at Tsh (key_digest key) v_leaf_indexes; bytes_at digest_share (key_digest key) digest_pointer;
         data_at_ Tsh t_address v_roots_address; data_at_ Tsh (tarray tuchar 160) v_nodes;
         data_at_ Tsh t_address v_leaf_address; hashes_at hashes_share (key_seed key) hashes;
         data_at_ output_share (tarray tuchar 16) public_key; fors_trees_at trees_share signature_pointer trees;
         prefix_at prefix_share (key_layer key) (key_tree key) prefix;
         bytes_at signature_share (key_signature key) signature_pointer; constants_in_memory gv))%assert.
  { entailer!. }
  { rename i into tree, H into inside. pose proof (fors_leaf_low (key_digest key) tree inside) as leaf_low.
    unfold fors_leaves_at. forward. rewrite Znth_upto by lia. fold (fors_leaves_at Tsh (key_digest key) v_leaf_indexes).
    forward_call (v_leaf_address, prefix, Tsh, prefix_share, key_layer key, key_tree key, Int.repr (key_pair key),
      Int.repr 0, Int.repr (fors_leaf (key_digest key) tree)).
    rewrite !Int.unsigned_repr by rep_lia.
    assert (address_is : bytes_of (fors_tree_address (key_layer key) (key_tree key) (key_pair key) 0 (fors_leaf (key_digest key) tree))
        = fors_address key 0 tree) by (unfold fors_address; rewrite Z.div_1_r; reflexivity).
    rewrite address_is. clear address_is.
    pose proof (fors_address_length key 0 tree) as address_length.
    pose proof (fors_value_length key tree 0 good inside ltac:(lia)) as preimage_length.
    unfold fors_trees_at, fors_pointers. forward. rewrite Znth_upto by lia.
    fold (fors_pointers signature_pointer). fold (fors_trees_at trees_share signature_pointer trees).
    rewrite (next_cells Tsh 64 640 (64 * tree) v_blocks) by lia.
    rewrite (bytes_cut_in_three signature_share (key_signature key) (224 * tree + 16 * 0) (224 * tree + 16 * 0 + 16)) by lia.
    fold (fors_value (key_signature key) tree 0). Intros.
    forward_call (offset_val (64 * tree) v_blocks, v_leaf_address, offset_val (224 * tree + 16 * 0) signature_pointer, Tsh, Tsh,
      signature_share, fors_address key 0 tree, fors_value (key_signature key) tree 0).
    fold (fors_leaf_block key tree).
    sep_apply (one_more_block (fors_leaf_block key) tree v_blocks ltac:(lia)
      (fun other other_inside => fors_leaf_block_length key other good ltac:(lia))).
    pose proof (range_put_back signature_share (key_signature key) (224 * tree + 16 * 0) (224 * tree + 16 * 0 + 16)
      signature_pointer ltac:(lia) ltac:(lia)) as signature_again.
    fold (fors_value (key_signature key) tree 0) in signature_again. sep_apply signature_again. clear signature_again.
    sep_apply (address_forgotten (fors_address key 0 tree) v_leaf_address address_length).
    replace (64 * (tree + 1)) with (64 * tree + 64) by lia. entailer!. }
  sep_apply (everything_written Tsh 640 (64 * 10) v_blocks eq_refl).
  (* Their hashes are the leaves. *)
  pose proof (ten_blocks_count (fors_leaf_block key)) as leaves_count.
  pose proof (ten_blocks_whole (fors_leaf_block key) (fun tree inside => fors_leaf_block_length key tree good inside)) as leaves_whole.
  pose proof (leaves_hashed key good) as leaves_are.
  set (leaf_blocks := map (fors_leaf_block key) (upto 10)) in *. clearbody leaf_blocks.
  forward_call (hashes, v_blocks, v_nodes, hashes_share, Tsh, Tsh, key_seed key, leaf_blocks, gv).
  { rewrite leaves_count. entailer!. }
  { rewrite leaves_count. cancel. }
  rewrite leaves_are. clear leaves_are.
  sep_apply (bytes_to_overwrite Tsh (concat leaf_blocks) 640 v_blocks
    ltac:(rewrite (concat_of_same_size _ 64 leaves_whole), leaves_count; reflexivity)).
  clear leaves_count leaves_whole leaf_blocks.
  (* Thirteen levels: the ten nodes of a level become those of the next one. *)
  forward_for_simple_bound 13 (EX level : Z,
    PROP ()
    LOCAL (lvar _roots_address t_address v_roots_address; lvar _nodes (tarray t_hash_value 10) v_nodes;
           lvar _leaf_address t_address v_leaf_address; lvar _blocks (tarray t_block 10) v_blocks;
           lvar _leaf_indexes (tarray tuint 10) v_leaf_indexes; gvars gv; temp _hashes hashes; temp _public_key public_key;
           temp _trees trees; temp _message_digest digest_pointer; temp _tree prefix;
           temp _keypair_index (Vint (Int.repr (key_pair key))))
    SEP (data_at_ Tsh (tarray tuchar 640) v_blocks; bytes_at Tsh (concat (fors_nodes key level)) v_nodes;
         fors_leaves_at Tsh (key_digest key) v_leaf_indexes; bytes_at digest_share (key_digest key) digest_pointer;
         data_at_ Tsh t_address v_roots_address; data_at_ Tsh t_address v_leaf_address;
         hashes_at hashes_share (key_seed key) hashes; data_at_ output_share (tarray tuchar 16) public_key;
         fors_trees_at trees_share signature_pointer trees;
         prefix_at prefix_share (key_layer key) (key_tree key) prefix;
         bytes_at signature_share (key_signature key) signature_pointer; constants_in_memory gv))%assert.
  { entailer!. }
  { rename i into level, H into level_inside.
    forward_call (v_blocks, v_nodes, trees, v_leaf_indexes, prefix, signature_pointer, trees_share, prefix_share,
      signature_share, key, level).
    pose proof (ten_blocks_count (fors_block key level)) as parents_count.
    pose proof (ten_blocks_whole (fors_block key level)
      (fun tree inside => fors_block_length key level tree good level_inside inside)) as parents_whole.
    pose proof (parents_hashed key level good level_inside) as parents_are.
    set (parent_blocks := map (fors_block key level) (upto 10)) in *. clearbody parent_blocks.
    sep_apply (bytes_to_overwrite Tsh (concat (fors_nodes key level)) 160 v_nodes (fors_nodes_length key level)).
    forward_call (hashes, v_blocks, v_nodes, hashes_share, Tsh, Tsh, key_seed key, parent_blocks, gv).
    { rewrite parents_count. entailer!. }
    { rewrite parents_count. cancel. }
    rewrite parents_are.
    sep_apply (bytes_to_overwrite Tsh (concat parent_blocks) 640 v_blocks
      ltac:(rewrite (concat_of_same_size _ 64 parents_whole), parents_count; reflexivity)).
    entailer!. }
  (* The key of the ten roots. *)
  forward_call (v_roots_address, prefix, Tsh, prefix_share, key_layer key, key_tree key, Int.repr (key_pair key)).
  rewrite Int.unsigned_repr by rep_lia.
  pose proof (fors_key_reached key) as key_is.
  set (roots_address := bytes_of (fors_roots_address (key_layer key) (key_tree key) (key_pair key))) in *.
  assert (roots_address_length : Zlength roots_address = 22) by apply pack_address_length.
  pose proof (fors_nodes_length key 13) as roots_length.
  rewrite <- (part_with_bytes Tsh (concat (fors_nodes key 13)) v_nodes) by lia.
  forward_call (hashes, public_key, v_roots_address, v_nodes, hashes_share, output_share, Tsh, Tsh, key_seed key,
    roots_address, concat (fors_nodes key 13), gv).
  rewrite key_is, part_with_bytes by lia.
  (* The stack is given back. *)
  sep_apply (bytes_to_overwrite Tsh (concat (fors_nodes key 13)) 160 v_nodes roots_length).
  sep_apply (address_forgotten roots_address v_roots_address roots_address_length).
  rewrite <- (cells_of_an_object Tsh (tarray t_block 10) 640) by (reflexivity || lia || assumption).
  rewrite <- (cells_of_an_object Tsh (tarray t_hash_value 10) 160) by (reflexivity || lia || assumption).
  unfold fors_leaves_at.
  sep_apply (data_at_data_at_ Tsh (tarray tuint 10)
    (map (fun tree => Vint (Int.repr (fors_leaf (key_digest key) tree))) (upto 10)) v_leaf_indexes).
  entailer!.
Qed.
