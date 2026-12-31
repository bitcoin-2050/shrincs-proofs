(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The hypertree in C (src/verify.h): the loop of hypertree_verify of the BIP. After each layer, the layers left to climb
   lead to the same root. *)

Require Import VST.floyd.proofauto.
From ShrincsC Require Import library.
From ShrincsProofsC Require Import SpecificationSha256 SpecificationAddresses SpecificationHashes SpecificationStateful
  SpecificationStateless ProgramSha256 ProgramStandardLibrary ProgramStream ProgramTweakable ChainOrder ProgramWotsTw
  ProgramXmss ProgramHypertree HashFacts VerifDigest VerifTweakable VerifChains StatefulFacts VerifXmss.
Local Open Scope Z_scope.

(* ---- Hashes are bytes ---- *)

Lemma digest_is_bytes : forall message, byte_values (bytes_of (sha256 message)) = sha256 message.
Proof.
  intros. unfold sha256, digest_bytes. cbn [flat_map].
  rewrite !VerifAddresses.bytes_of_app, !byte_values_app, !byte_values_of_big_endian. reflexivity.
Qed.

Lemma tweakable_hash_is_bytes : forall pk_seed address input,
  byte_values (bytes_of (tweakable_hash pk_seed address input)) = tweakable_hash pk_seed address input.
Proof.
  intros. unfold tweakable_hash. set (digest := sha256 _).
  assert (cut : bytes_of (firstn 16 digest) = firstn 16 (bytes_of digest)) by (unfold bytes_of; rewrite firstn_map; reflexivity).
  rewrite cut, byte_values_firstn. unfold digest. rewrite digest_is_bytes. reflexivity.
Qed.

Lemma wots_tw_key_is_bytes : forall pk_seed chain_values message layer tree_address keypair_index,
  byte_values (wots_tw_key pk_seed chain_values message layer tree_address keypair_index)
  = wots_tw_public_key_from_signature (byte_values chain_values) (byte_values message) (byte_values pk_seed) layer
      tree_address keypair_index.
Proof. intros. unfold wots_tw_key, wots_tw_public_key_from_signature. apply tweakable_hash_is_bytes. Qed.

Lemma wots_tw_key_length : forall pk_seed chain_values message layer tree_address keypair_index,
  Zlength (wots_tw_key pk_seed chain_values message layer tree_address keypair_index) = 16.
Proof.
  intros. pose proof (tweakable_hash_length pk_seed [] []) as same_size. unfold wots_tw_key, wots_tw_public_key_from_signature.
  unfold tweakable_hash_bytes, tweakable_hash, bytes_of in *. rewrite Zlength_map, Zlength_correct, length_firstn in *.
  unfold sha256, digest_bytes in *. cbn [flat_map] in *. rewrite !length_app in *. unfold big_endian in *.
  rewrite !length_map, !length_rev, !length_seq in *. reflexivity.
Qed.

(* ---- One layer ---- *)

Definition layer_values (layers : list byte) (layer : Z) : list byte := sublist (704 * layer) (704 * layer + 560) layers.
Definition layer_path (layers : list byte) (layer : Z) : list byte :=
  sublist (704 * layer + 560) (704 * layer + 704) layers.

Definition layer_root (pk_seed layers message : list byte) (layer tree_index leaf_index : Z) : list byte :=
  xmss_node pk_seed layer tree_index leaf_index (layer_path layers layer)
    (wots_tw_key pk_seed (layer_values layers layer) message layer tree_index leaf_index) 9.

Lemma slice_of_layer : forall layers layer first last, 0 <= layer -> 0 <= first <= last -> last <= 704 ->
  slice (slice (byte_values layers) (Z.to_nat layer * 704) ((Z.to_nat layer + 1) * 704)) (Z.to_nat first) (Z.to_nat last)
  = byte_values (sublist (704 * layer + first) (704 * layer + last) layers).
Proof.
  intros layers layer first last layer_low ordered inside. unfold slice, sublist.
  rewrite byte_values_skipn, byte_values_firstn, !skipn_firstn_comm, skipn_skipn, firstn_firstn by lia. f_equal; [lia |].
  f_equal. lia.
Qed.

Lemma layer_root_of_the_bip : forall pk_seed layers message layer tree_index leaf_index, 0 <= layer ->
  byte_values (layer_root pk_seed layers message layer tree_index leaf_index)
  = xmss_public_key_from_signature leaf_index
      (slice (byte_values layers) (Z.to_nat layer * xmss_signature_size) ((Z.to_nat layer + 1) * xmss_signature_size))
      (byte_values message) (byte_values pk_seed) layer tree_index.
Proof.
  intros pk_seed layers message layer tree_index leaf_index layer_low. unfold layer_root, xmss_node.
  rewrite xmss_climb_is_bytes, wots_tw_key_is_bytes.
  pose proof (slice_of_layer layers layer 0 560 ltac:(lia) ltac:(lia) ltac:(lia)) as values_are.
  rewrite Z.add_0_r in values_are. fold (layer_values layers layer) in values_are.
  pose proof (slice_of_layer layers layer 560 704 ltac:(lia) ltac:(lia) ltac:(lia)) as path_is.
  fold (layer_path layers layer) in path_is. rewrite <- values_are, <- path_is. reflexivity.
Qed.

(* What is left to climb from a layer leads to the root. *)
Definition leads_to (pk_seed layers root : list byte) (layer : Z) (message : list byte) (tree_index leaf_index : Z) : Prop :=
  bytes_of (hypertree_root (byte_values layers) (byte_values pk_seed) (Z.to_nat (5 - layer)) (Z.to_nat layer)
    (byte_values message) tree_index leaf_index) = root.

Lemma leads_to_next : forall pk_seed layers root layer message tree_index leaf_index, 0 <= layer < 5 ->
  leads_to pk_seed layers root layer message tree_index leaf_index ->
  leads_to pk_seed layers root (layer + 1) (layer_root pk_seed layers message layer tree_index leaf_index)
    (tree_index / 512) (tree_index mod 512).
Proof.
  intros pk_seed layers root layer message tree_index leaf_index inside. unfold leads_to.
  replace (Z.to_nat (5 - layer)) with (S (Z.to_nat (5 - (layer + 1)))) by lia.
  replace (Z.to_nat (layer + 1)) with (S (Z.to_nat layer)) by lia. intros leads. rewrite <- leads.
  rewrite layer_root_of_the_bip by lia. cbn [hypertree_root]. rewrite Z2Nat.id by lia. reflexivity.
Qed.

Lemma Znth_layer_pointers : forall layers_pointer layer, 0 <= layer < 5 ->
  Znth layer (layer_pointers layers_pointer)
  = (offset_val (704 * layer) layers_pointer, offset_val (704 * layer + 560) layers_pointer).
Proof.
  intros layers_pointer layer inside. unfold layer_pointers.
  rewrite Znth_map by (rewrite upto_length; lia). rewrite Znth_upto by lia. reflexivity.
Qed.

(* The tree above, and its leaf, as the machine computes them. *)
Lemma tree_above : forall tree_index, 0 <= tree_index < 18446744073709551616 ->
  Int64.shru (Int64.repr tree_index) (Int64.repr 9) = Int64.repr (tree_index / 512).
Proof.
  intros tree_index inside. rewrite Int64.shru_div_two_p. change (two_p (Int64.unsigned (Int64.repr 9))) with 512.
  rewrite Int64.unsigned_repr by rep_lia. reflexivity.
Qed.

Lemma leaf_above : forall tree_index, 0 <= tree_index < 18446744073709551616 ->
  Int.repr (Int64.unsigned (Int64.modu (Int64.repr tree_index) (Int64.shl (Int64.repr 1) (Int64.repr 9))))
  = Int.repr (tree_index mod 512).
Proof.
  intros tree_index inside. change (Int64.shl (Int64.repr 1) (Int64.repr 9)) with (Int64.repr 512). unfold Int64.modu.
  pose proof (Z.mod_pos_bound tree_index 512 ltac:(lia)).
  rewrite !(Int64.unsigned_repr tree_index), (Int64.unsigned_repr 512), Int64.unsigned_repr by rep_lia. reflexivity.
Qed.

(* ---- The five layers ---- *)

Lemma body_hypertree_root : semax_body Vprog ProgramHypertree.Gprog f_shrincs_hypertree_root hypertree_root_spec.
Proof.
  start_function. rename H into layers_length, H0 into key_length, H1 into tree_range, H2 into leaf_range.
  forward_call (v_message, key_pointer, Tsh, key_share, fors_key).
  { rewrite key_length. entailer!. }
  { rewrite key_length. cancel. }
  forward. forward.
  remember (hypertree_root_bytes pk_seed layers fors_key tree_index leaf_index) as final eqn: final_is.
  assert_PROP (isptr layers_pointer) as layers_somewhere by (unfold bytes_at at 3; entailer!).
  forward_for_simple_bound 5 (EX layer : Z, EX message : list byte, EX tree_now : Z, EX leaf_now : Z,
    PROP (Zlength message = 16; 0 <= tree_now < 2 ^ 64; 0 <= leaf_now < 2 ^ 32;
          leads_to pk_seed layers final layer message tree_now leaf_now)
    LOCAL (temp _tree_index (Vlong (Int64.repr tree_now)); temp _leaf_index (Vint (Int.repr leaf_now));
           lvar _wots_public_key (tarray tuchar 16) v_wots_public_key; lvar _tree t_address_prefix v_tree;
           lvar _message (tarray tuchar 16) v_message; gvars gv; temp _hashes hashes; temp _root root;
           temp _signature view)
    SEP (bytes_at Tsh message v_message; bytes_at key_share fors_key key_pointer;
         data_at_ Tsh (tarray tuchar 16) v_wots_public_key; data_at_ Tsh t_address_prefix v_tree;
         hashes_at hashes_share pk_seed hashes; data_at_ root_share (tarray tuchar 16) root;
         field_at view_share t_stateless_signature (DOT _layers) (layer_pointers layers_pointer) view;
         bytes_at layers_share layers layers_pointer; constants_in_memory gv))%assert.
  { Exists fors_key tree_index leaf_index. entailer!. }
  { Intros. rename message into message_now, H into inside, H0 into message_length, H1 into tree_now_range,
      H2 into leaf_now_range, H3 into leads.
    forward. forward.
    change (2 ^ 64) with 18446744073709551616 in *. change (2 ^ 32) with 4294967296 in *.
    assert (layer_byte : Int.zero_ext 8 (Int.zero_ext 8 (Int.repr i)) = Int.repr i)
      by (rewrite Int.zero_ext_idem by lia; apply zero_ext_inrange; simpl; rewrite Int.unsigned_repr by rep_lia; rep_lia).
    rewrite ?layer_byte.
    fold (prefix_at Tsh i tree_now v_tree).
    forward.
    { entailer!. rewrite Znth_layer_pointers by lia. simpl. destruct layers_pointer; try contradiction; exact I. }
    rewrite Znth_layer_pointers by lia. cbn [fst snd].
    pose proof (leads_to_next pk_seed layers final i message_now tree_now leaf_now inside leads) as next_leads.
    assert (values_length : Zlength (layer_values layers i) = 560) by (unfold layer_values; rewrite Zlength_sublist; lia).
    assert (path_length : Zlength (layer_path layers i) = 144) by (unfold layer_path; rewrite Zlength_sublist; lia).
    rewrite (bytes_cut_in_three layers_share layers (704 * i) (704 * i + 560)) by lia. Intros.
    fold (layer_values layers i).
    forward_call (hashes, v_wots_public_key, offset_val (704 * i) layers_pointer, v_message, v_tree, hashes_share, Tsh,
      layers_share, Tsh, Tsh, pk_seed, layer_values layers i, message_now, i, tree_now, leaf_now, gv).
    pose proof (wots_tw_key_length pk_seed (layer_values layers i) message_now i tree_now leaf_now) as wots_length.
    remember (wots_tw_key pk_seed (layer_values layers i) message_now i tree_now leaf_now) as wots_key eqn: wots_key_is.
    gather_SEP (bytes_at layers_share (sublist 0 (704 * i) layers) _) (bytes_at layers_share (layer_values layers i) _)
      (bytes_at layers_share (sublist (704 * i + 560) (Zlength layers) layers) _).
    replace_SEP 0 (bytes_at layers_share layers layers_pointer).
    { entailer!. rewrite (bytes_cut_in_three layers_share layers (704 * i) (704 * i + 560) layers_pointer) by lia.
      fold (layer_values layers i). cancel. }
    forward.
    { entailer!. rewrite Znth_layer_pointers by lia. simpl. destruct layers_pointer; try contradiction; exact I. }
    rewrite Znth_layer_pointers by lia. cbn [fst snd].
    rewrite (bytes_cut_in_three layers_share layers (704 * i + 560) (704 * i + 704)) by lia. Intros.
    fold (layer_path layers i).
    sep_apply (bytes_to_overwrite Tsh message_now 16 v_message message_length).
    forward_call (hashes, v_message, v_wots_public_key, v_tree, offset_val (704 * i + 560) layers_pointer, hashes_share,
      Tsh, Tsh, Tsh, layers_share, pk_seed, wots_key, i, tree_now, leaf_now, layer_path layers i, gv).
    assert (root_is : xmss_node pk_seed i tree_now leaf_now (layer_path layers i) wots_key 9
        = layer_root pk_seed layers message_now i tree_now leaf_now) by (rewrite wots_key_is; reflexivity).
    rewrite root_is.
    assert (root_length : Zlength (layer_root pk_seed layers message_now i tree_now leaf_now) = 16)
      by (rewrite <- root_is; apply xmss_node_length; [lia | exact wots_length]).
    remember (layer_root pk_seed layers message_now i tree_now leaf_now) as next_message eqn: next_message_is.
    gather_SEP (bytes_at layers_share (sublist 0 (704 * i + 560) layers) _) (bytes_at layers_share (layer_path layers i) _)
      (bytes_at layers_share (sublist (704 * i + 704) (Zlength layers) layers) _).
    replace_SEP 0 (bytes_at layers_share layers layers_pointer).
    { entailer!. rewrite (bytes_cut_in_three layers_share layers (704 * i + 560) (704 * i + 704) layers_pointer) by lia.
      fold (layer_path layers i). cancel. }
    forward. forward.
    sep_apply (bytes_to_overwrite Tsh wots_key 16 v_wots_public_key wots_length).
    unfold prefix_at. sep_apply (data_at_data_at_ Tsh t_address_prefix (Vint (Int.repr i), Vlong (Int64.repr tree_now))
      v_tree).
    Exists next_message (tree_now / 512) (tree_now mod 512).
    pose proof (Z.mod_pos_bound tree_now 512 ltac:(lia)).
    assert (0 <= tree_now / 512 < 18446744073709551616)
      by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    entailer!. rewrite tree_above, leaf_above by lia. split; reflexivity. }
  Intros message_last tree_last leaf_last. rename H into last_length, H0 into tree_last_range, H1 into leaf_last_range,
    H2 into last_leads.
  assert (root_reached : message_last = final).
  { rewrite <- last_leads. cbn [Z.sub Z.to_nat hypertree_root]. symmetry. apply bytes_of_byte_values. }
  rewrite root_reached in *. clear root_reached last_leads.
  forward_call (root, v_message, root_share, Tsh, final).
  { rewrite last_length. entailer!. }
  { rewrite last_length. cancel. }
  sep_apply (bytes_to_overwrite Tsh final 16 v_message last_length).
  entailer!.
Qed.
