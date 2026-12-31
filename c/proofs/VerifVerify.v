(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The verification of a signature with state in C (src/verify.h): the library accepts exactly when shrincs_verify of
   the BIP does. *)

Require Import VST.floyd.proofauto.
From ShrincsC Require Import library.
From ShrincsProofsC Require Import SpecificationBase2b SpecificationIndexes SpecificationSha256 SpecificationAddresses
  SpecificationHashes SpecificationStateful SpecificationVerify ProgramIndexes ProgramSha256 ProgramStandardLibrary
  ProgramStream ProgramTweakable ProgramMessageDigest ChainOrder ProgramChains ProgramWotsC ProgramTrees
  ProgramSignature ProgramVerify HashFacts BigEndian Cells VerifStream VerifDigest VerifAddresses VerifTweakable
  VerifMessageDigest VerifChains StatefulFacts VerifWotsC VerifSignature VerifTrees.
Local Open Scope Z_scope.

(* ---- The parts of a well formed signature ---- *)

Lemma well_formed_means : forall signature height, 0 <= height < 255 -> well_formed signature height = true ->
  1 <= leaf_index_size (255 - height) <= 4 /\ Zlength signature = header_size height + 514 + 16 * (255 - height)
  /\ 0 <= leaf_index_of signature height < 2 ^ 32 /\ 0 <= counter_of signature height < 2 ^ 16.
Proof.
  intros signature height height_range formed. unfold well_formed in formed. rewrite !andb_true_iff in formed.
  destruct formed as [_ right_length]. apply Z.eqb_eq in right_length.
  pose proof (index_size_range height height_range) as size_range.
  split; [exact size_range |]. split; [exact right_length |]. unfold header_size in *.
  split.
  - pose proof (number_of_bound (sublist 17 (17 + leaf_index_size (255 - height)) signature)) as bound.
    rewrite Zlength_sublist in bound by lia.
    assert (256 ^ (17 + leaf_index_size (255 - height) - 17) <= 256 ^ 4) by (apply Z.pow_le_mono_r; lia).
    change (256 ^ 4) with (2 ^ 32) in *. unfold leaf_index_of, header_size. lia.
  - pose proof (number_of_bound (sublist (17 + leaf_index_size (255 - height)) (17 + leaf_index_size (255 - height) + 2) signature)) as bound.
    rewrite Zlength_sublist in bound by lia.
    replace (17 + leaf_index_size (255 - height) + 2 - (17 + leaf_index_size (255 - height))) with 2 in bound by lia.
    change (256 ^ 2) with (2 ^ 16) in bound. unfold counter_of, header_size. exact bound.
Qed.

Lemma two_bytes_again : forall high low, big_endian 2 (number_of [high; low]) = byte_values [high; low].
Proof.
  intros high low.
  assert (number_is : number_of [high; low] = Byte.unsigned high * 256 + Byte.unsigned low).
  { change [high; low] with ([high] ++ [low]). rewrite number_of_one_more.
    pose proof (number_of_one_more [] high) as first_byte. cbn [app] in first_byte. rewrite first_byte.
    change (number_of []) with 0. lia. }
  rewrite number_is. unfold big_endian, byte_values. cbn [seq rev app map]. change (Z.of_nat 1) with 1.
  change (Z.of_nat 0) with 0. change (256 ^ 1) with 256. change (256 ^ 0) with 1. rewrite Z.div_1_r.
  rewrite Z.div_add_l, (Z.div_small (Byte.unsigned low)), Z.add_0_r by rep_lia.
  rewrite (Z.mod_small (Byte.unsigned high)) by rep_lia.
  replace (Byte.unsigned high * 256 + Byte.unsigned low) with (Byte.unsigned low + Byte.unsigned high * 256) by lia.
  rewrite Z_mod_plus_full, Z.mod_small by rep_lia. reflexivity.
Qed.

(* The first 514 bytes of the tree part are the WOTS+C signature, the rest is the path. *)
Lemma root_of_the_bip : forall pk_seed signature height digest, 0 <= height < 255 -> well_formed signature height = true ->
  root_of pk_seed signature height digest
  = Datatypes.option_map (fun key => fxmss_climb (byte_values pk_seed) height (leaf_index_of signature height)
        (byte_values (path_of signature height)) key (Z.to_nat (255 - height)))
      (wots_c_key pk_seed (counter_of signature height) (chain_values_of signature height) digest height
        (leaf_index_of signature height)).
Proof.
  intros pk_seed signature height digest height_range formed.
  destruct (well_formed_means signature height height_range formed) as (size_range & right_length & index_range & counter_range).
  assert (header_is : header_size height = 17 + leaf_index_size (255 - height)) by reflexivity.
  unfold root_of, fxmss_public_key_from_signature, wots_c_key. unfold fxmss_height.
  assert (first_part : slice (byte_values (tree_part signature height)) 0 514
      = wots_c_signature (counter_of signature height) (chain_values_of signature height)).
  { set (counter_bytes := sublist (header_size height) (header_size height + 2) signature).
    assert (two_bytes : counter_bytes = [Znth 0 counter_bytes; Znth 1 counter_bytes]).
    { assert (Zlength counter_bytes = 2) by (unfold counter_bytes; rewrite Zlength_sublist by lia; lia). list_solve. }
    unfold wots_c_signature. change (counter_of signature height) with (number_of counter_bytes).
    rewrite two_bytes at 1. rewrite two_bytes_again, <- two_bytes. unfold chain_values_of.
    rewrite <- byte_values_app. unfold counter_bytes. rewrite <- sublist_split by lia.
    unfold slice, tree_part. cbn [skipn]. rewrite <- byte_values_firstn. f_equal.
    unfold sublist. rewrite (firstn_all2 signature) by (rewrite Zlength_correct; lia).
    rewrite skipn_firstn_comm. f_equal. lia. }
  assert (last_part : skipn 514 (byte_values (tree_part signature height)) = byte_values (path_of signature height)).
  { rewrite <- byte_values_skipn. f_equal. unfold tree_part, path_of, sublist.
    rewrite (firstn_all2 signature) by (rewrite Zlength_correct; lia). rewrite skipn_skipn. f_equal. lia. }
  rewrite first_part, last_part. reflexivity.
Qed.

(* ---- The root that a signature leads to ---- *)

(* The public key of a leaf is a hash: its numbers are bytes. *)
Lemma leaf_key_is_bytes : forall pk_seed counter chain_values digest height index key, 0 <= counter < 2 ^ 16 ->
  Zlength chain_values = 512 -> wots_c_key pk_seed counter chain_values digest height index = Some key ->
  exists leaf_key, key = byte_values leaf_key /\ Zlength leaf_key = 16.
Proof.
  intros pk_seed counter chain_values digest height index key counter_range whole found.
  rewrite wots_c_key_of_the_bip in found by exact counter_range.
  destruct (wots_c_constant_sum_indexes _) as [indexes |] eqn: accepted; [| discriminate].
  cbn [Datatypes.option_map] in found. injection found as key_is.
  destruct (indexes_are_low _ _ accepted) as [low _].
  exists (tweakable_hash_bytes pk_seed (bytes_of (wots_c_public_key_address height index))
    (concat (values_walked pk_seed (walk_of_leaf height index indexes nullval nullval nullval)
      (value_pieces 32 chain_values)))).
  split; [| apply tweakable_hash_length].
  rewrite byte_values_of_tweakable_hash, leaf_walked by assumption. unfold wots_c_public_key_address.
  rewrite byte_values_of_an_address. symmetry. exact key_is.
Qed.

(* The leaf inside a view, apart from the rest. *)
Definition leaf_of (view : val) : val := field_address t_stateful_signature (DOT _leaf) view.

Lemma leaf_aside : forall view_share signature height signature_pointer view,
  data_at view_share t_stateful_signature (view_of signature height signature_pointer) view
  |-- leaf_at view_share height (leaf_index_of signature height) (leaf_of view)
      * (leaf_at view_share height (leaf_index_of signature height) (leaf_of view)
         -* data_at view_share t_stateful_signature (view_of signature height signature_pointer) view).
Proof.
  intros. unfold view_of, leaf_at, leaf_of.
  unfold_data_at (data_at view_share t_stateful_signature _ view).
  rewrite (field_at_data_at _ _ (DOT _leaf)). cancel. apply -> wand_sepcon_adjoint. cancel.
Qed.

Lemma body_stateful_root_from_signature : semax_body Vprog Gprog f_shrincs_stateful_root_from_signature
  stateful_root_from_signature_spec.
Proof.
  start_function. rename H into height_range, H0 into formed, H1 into digest_length.
  destruct (well_formed_means signature height height_range formed) as (size_range & right_length & index_range & counter_range).
  assert (header_is : header_size height = 17 + leaf_index_size (255 - height)) by reflexivity.
  pose proof (root_of_the_bip pk_seed signature height digest height_range formed) as root_is.
  change (2 ^ 32) with 4294967296 in index_range. pose proof counter_range as counter_small.
  change (2 ^ 16) with 65536 in counter_small.
  assert_PROP (isptr signature_pointer) as somewhere by (unfold bytes_at; entailer!).
  assert_PROP (field_compatible t_stateful_signature [] view) as view_fits by entailer!.
  pose proof (proj1 view_fits) as view_somewhere.
  unfold view_of. forward.
  { entailer!. rep_lia. }
  forward. forward. forward.
  assert (height_there : Int.zero_ext 8 (Int.repr height) = Int.repr height)
    by (apply zero_ext_inrange; simpl; rewrite Int.unsigned_repr by rep_lia; rep_lia).
  rewrite height_there, Int.unsigned_repr by rep_lia.
  forward.
  { entailer!. rep_lia. }
  forward.
  fold (prefix_at Tsh height (leaf_index_of signature height) v_leaf_prefix).
  fold (view_of signature height signature_pointer).
  (* The values of the chains, between the counter and the path. *)
  assert (values_length : Zlength (chain_values_of signature height) = 512)
    by (unfold chain_values_of; rewrite Zlength_sublist by lia; lia).
  rewrite (bytes_cut_in_three signature_share signature (header_size height + 2) (header_size height + 514)) by lia. Intros.
  fold (chain_values_of signature height) (path_of signature height).
  forward_call (hashes, v_leaf_public_key, offset_val (header_size height + 2) signature_pointer, digest_pointer,
    v_leaf_prefix, hashes_share, Tsh, signature_share, digest_share, Tsh, pk_seed, counter_of signature height,
    chain_values_of signature height, digest, height, leaf_index_of signature height, gv).
  destruct (wots_c_key pk_seed (counter_of signature height) (chain_values_of signature height) digest height
    (leaf_index_of signature height)) as [key |] eqn: found; cbn [Datatypes.option_map] in root_is;
    unfold is_found at 1; unfold found_at at 1.
  { destruct (leaf_key_is_bytes _ _ _ _ _ _ _ counter_range values_length found) as (leaf_key & key_is & key_length).
    subst key. rewrite bytes_of_byte_values.
    forward_if; [discriminate |].
    unfold view_of. forward. forward. fold (view_of signature height signature_pointer).
    sep_apply (leaf_aside view_share signature height signature_pointer view). Intros.
    assert (path_length : Zlength (path_of signature height) = 16 * (255 - height))
      by (unfold path_of; rewrite Zlength_sublist by lia; lia).
    forward_call (hashes, root, v_leaf_public_key, leaf_of view, offset_val (header_size height + 514) signature_pointer,
      hashes_share, root_share, Tsh, view_share, signature_share, pk_seed, leaf_key, height, leaf_index_of signature height,
      path_of signature height, 255 - height, gv).
    { entailer!. simpl. unfold leaf_of. rewrite field_address_offset by auto with field_compatible. reflexivity. }
    sep_apply (modus_ponens_wand (leaf_at view_share height (leaf_index_of signature height) (leaf_of view))).
    sep_apply (bytes_to_overwrite Tsh leaf_key 16 v_leaf_public_key key_length).
    unfold prefix_at. sep_apply (data_at_data_at_ Tsh t_address_prefix
      (Vint (Int.repr height), Vlong (Int64.repr (leaf_index_of signature height))) v_leaf_prefix).
    forward. rewrite root_is. unfold is_found, found_at, climbed.
    rewrite (bytes_cut_in_three signature_share signature (header_size height + 2) (header_size height + 514)) by lia.
    fold (chain_values_of signature height) (path_of signature height). entailer!. }
  forward_if; [| exfalso; apply H; reflexivity].
  unfold prefix_at. sep_apply (data_at_data_at_ Tsh t_address_prefix
    (Vint (Int.repr height), Vlong (Int64.repr (leaf_index_of signature height))) v_leaf_prefix).
  forward. rewrite root_is. unfold is_found, found_at.
  rewrite (bytes_cut_in_three signature_share signature (header_size height + 2) (header_size height + 514)) by lia.
  fold (chain_values_of signature height) (path_of signature height). entailer!.
Qed.

(* ---- The path with state ---- *)

Lemma key_cut : forall key_share public_key pointer, Zlength public_key = 48 ->
  bytes_at key_share public_key pointer
  = (bytes_at key_share (seed_of public_key) pointer
     * bytes_at key_share (stateless_root_of public_key) (offset_val 16 pointer)
     * bytes_at key_share (stateful_root_of public_key) (offset_val 32 pointer))%logic.
Proof.
  intros key_share public_key pointer whole.
  rewrite (bytes_cut_in_three key_share public_key 16 32) by lia. rewrite whole. reflexivity.
Qed.

Lemma stateful_digest_length : forall randomizer pk_seed sf_root height index message,
  Zlength (stateful_digest_bytes randomizer pk_seed sf_root height index message) = 32.
Proof.
  intros. unfold stateful_digest_bytes, stateful_message_digest, bytes_of. rewrite Zlength_map, Zlength_correct.
  unfold sha256, digest_bytes. cbn [flat_map]. rewrite !length_app. unfold big_endian.
  rewrite !length_map, !length_rev, !length_seq. reflexivity.
Qed.

(* The root is a hash too. *)
Lemma root_is_bytes : forall pk_seed signature height digest root, 0 <= height < 255 -> well_formed signature height = true ->
  root_of pk_seed signature height digest = Some root ->
  exists root_bytes, root = byte_values root_bytes /\ Zlength root_bytes = 16.
Proof.
  intros pk_seed signature height digest root height_range formed found.
  destruct (well_formed_means signature height height_range formed) as (size_range & right_length & index_range & counter_range).
  assert (header_is : header_size height = 17 + leaf_index_size (255 - height)) by reflexivity.
  rewrite root_of_the_bip in found by assumption.
  destruct (wots_c_key _ _ _ _ _ _) as [key |] eqn: leaf_found; [| discriminate].
  cbn [Datatypes.option_map] in found. injection found as root_is.
  assert (values_length : Zlength (chain_values_of signature height) = 512)
    by (unfold chain_values_of; rewrite Zlength_sublist by lia; lia).
  destruct (leaf_key_is_bytes _ _ _ _ _ _ _ counter_range values_length leaf_found) as (leaf_key & key_is & key_length).
  subst key. exists (climbed pk_seed height (leaf_index_of signature height) (path_of signature height) leaf_key (255 - height)).
  split.
  - unfold climbed. rewrite climb_is_bytes. symmetry. exact root_is.
  - apply climbed_length; [lia | unfold path_of; rewrite Zlength_sublist by lia; lia | exact key_length].
Qed.

Lemma same_bytes_or_not : forall left right,
  left = right <-> same_bytes (byte_values left) (byte_values right) = true.
Proof.
  intros. unfold same_bytes. destruct (list_eq_dec Nat.eq_dec (byte_values left) (byte_values right)) as [same | different].
  - split; [reflexivity |]. intros _. rewrite <- (bytes_of_byte_values left), <- (bytes_of_byte_values right), same. reflexivity.
  - split; [| discriminate]. intros equal. subst. contradiction.
Qed.

Lemma body_verify_stateful : semax_body Vprog Gprog f_shrincs_verify_stateful verify_stateful_spec.
Proof.
  start_function. rename H into key_length, H0 into height_range, H1 into formed, H2 into short_context,
    H3 into short_message.
  destruct (well_formed_means signature height height_range formed) as (size_range & right_length & index_range & counter_range).
  assert (header_is : header_size height = 17 + leaf_index_size (255 - height)) by reflexivity.
  change (2 ^ 32) with 4294967296 in index_range. change (2 ^ 16) with 65536 in counter_range.
  set (root_part := (offset_val 16 public_key_pointer, key_share, stateless_root_of public_key) : message_part).
  assert_PROP (isptr signature_pointer /\ isptr public_key_pointer) as somewhere by (unfold bytes_at; entailer!).
  destruct somewhere as [signature_somewhere key_somewhere].
  assert_PROP (field_compatible t_stateful_signature [] view) as view_fits by entailer!.
  assert (seed_length : Zlength (seed_of public_key) = 16) by (unfold seed_of; rewrite Zlength_sublist; lia).
  assert (root_length : Zlength (stateful_root_of public_key) = 16) by (unfold stateful_root_of; rewrite Zlength_sublist; lia).
  assert (other_length : Zlength (stateless_root_of public_key) = 16) by (unfold stateless_root_of; rewrite Zlength_sublist; lia).
  assert (randomizer_length : Zlength (randomizer_of signature) = 16) by (unfold randomizer_of; rewrite Zlength_sublist; lia).
  assert_PROP (field_compatible t_tweakable_hash [] hashes) as hashes_fit
    by (sep_apply (hashes_somewhere Tsh (seed_of public_key) hashes); entailer!).
  pose proof (proj1 hashes_fit) as hashes_are_somewhere.
  forward. forward.
  assert (seed_place : force_val (sem_binary_operation' Oadd (tptr tuchar) tuint public_key_pointer (Vint (Int.repr 0)))
      = public_key_pointer) by (destruct public_key_pointer; try contradiction; simpl; rewrite Ptrofs.mul_zero, Ptrofs.add_zero; reflexivity).
  rewrite seed_place. clear seed_place.
  unfold view_of. forward.
  { entailer!. rep_lia. }
  forward. fold (view_of signature height signature_pointer).
  forward_call (v_leaf_position, Tsh, height, leaf_index_of signature height).
  assert (root_place : force_val (sem_binary_operation' Oadd (tptr tuchar) tuint public_key_pointer
        (eval_binop Omul tuint tuint (Vint (Int.repr 2)) (Vint (Int.repr 16)))) = offset_val 32 public_key_pointer)
    by (destruct public_key_pointer; try contradiction; reflexivity).
  rewrite root_place. clear root_place.
  unfold view_of. forward. forward. forward. forward. fold (view_of signature height signature_pointer).
  (* The randomizer is in the signature. *)
  rewrite (bytes_cut_in_three signature_share signature 1 17) by lia. Intros.
  fold (randomizer_of signature).
  set (randomizer_part := (offset_val 1 signature_pointer, signature_share, randomizer_of signature) : message_part).
  set (seed_part := (public_key_pointer, key_share, seed_of public_key) : message_part).
  set (goal_part := (offset_val 32 public_key_pointer, key_share, stateful_root_of public_key) : message_part).
  rewrite hashes_opened. Intros.
  assert (parts_there : (bytes_at signature_share (randomizer_of signature) (offset_val 1 signature_pointer)
      * bytes_at key_share (seed_of public_key) public_key_pointer
      * bytes_at key_share (stateful_root_of public_key) (offset_val 32 public_key_pointer))%logic
      = parts_at [randomizer_part; seed_part; goal_part]).
  { cbn [parts_at part_share part_bytes part_pointer fst snd randomizer_part seed_part goal_part].
    rewrite !part_with_bytes by lia. rewrite sepcon_emp, sepcon_assoc. reflexivity. }
  sep_apply (derives_refl' _ _ parts_there).
  assert (bound_length : 57 + Zlength (bound_bytes (Zlength (part_bytes context)) [context; root_part; message]) < 2 ^ 61).
  { unfold bound_bytes, bound_header. cbn [map concat]. rewrite app_nil_r, !Zlength_app, !Zlength_cons, Zlength_nil.
    change (part_bytes root_part) with (stateless_root_of public_key). lia. }
  forward_call (engine_of hashes, v_digest_key, v_leaf_position, bound, v_message_digest, Tsh, Tsh, Tsh, Tsh, Tsh,
    (randomizer_part, seed_part, goal_part), [context; root_part; message], Zlength (part_bytes context),
    (height, leaf_index_of signature height), gv).
  { entailer!. simpl. unfold engine_of. rewrite field_address_offset by auto with field_compatible. reflexivity. }
  { repeat constructor; assumption. }
  set (digest := stateful_digest_bytes _ _ _ _ _ _).
  assert (digest_length : Zlength digest = 32) by apply stateful_digest_length.
  (* The key and the signature are whole again. *)
  rewrite <- parts_there. Intros.
  assert (hashes_again : engine_at Tsh (engine_of hashes)
      * data_at Tsh t_state (stored_words (seeded_state (seed_of public_key))) (seeded_of hashes)
      |-- hashes_at Tsh (seed_of public_key) hashes) by (rewrite hashes_opened; entailer!).
  sep_apply hashes_again. clear hashes_again.
  assert (signature_again : bytes_at signature_share (sublist 0 1 signature) signature_pointer
      * bytes_at signature_share (randomizer_of signature) (offset_val 1 signature_pointer)
      * bytes_at signature_share (sublist 17 (Zlength signature) signature) (offset_val 17 signature_pointer)
      |-- bytes_at signature_share signature signature_pointer)
    by (rewrite (bytes_cut_in_three signature_share signature 1 17) by lia; apply derives_refl).
  sep_apply signature_again. clear signature_again.
  forward_call (hashes, v_root, view, v_message_digest, signature_pointer, Tsh, Tsh, view_share, Tsh, signature_share,
    seed_of public_key, signature, height, digest, gv).
  assert (valid_is : stateful_signature_is_valid public_key signature height (bound_to context root_part message)
      = match root_of (seed_of public_key) signature height digest with
        | Some root => same_bytes root (byte_values (stateful_root_of public_key)) | None => false end) by reflexivity.
  (* What stays on the stack is forgotten. *)
  assert (position_length : Zlength (leaf_position height (leaf_index_of signature height)) = 9) by apply leaf_position_length.
  sep_apply (bytes_to_overwrite Tsh digest 32 v_message_digest digest_length).
  sep_apply (bytes_to_overwrite Tsh (leaf_position height (leaf_index_of signature height)) 9 v_leaf_position position_length).
  unfold digest_key_at. sep_apply (data_at_data_at_ Tsh t_digest_key (part_pointer randomizer_part,
    (part_pointer seed_part, part_pointer goal_part)) v_digest_key).
  destruct (root_of (seed_of public_key) signature height digest) as [root |] eqn: found; unfold is_found, found_at.
  { destruct (root_is_bytes _ _ _ _ _ height_range formed found) as (root_bytes & root_values & root_bytes_length).
    subst root. rewrite bytes_of_byte_values.
    forward_if; [discriminate |].
    forward_call (v_root, offset_val 32 public_key_pointer, Tsh, key_share, root_bytes, stateful_root_of public_key).
    { rewrite root_bytes_length. entailer!. }
    Intros answer. rename H0 into answer_is. rewrite (same_bytes_or_not root_bytes) in answer_is. rewrite <- valid_is in answer_is.
    sep_apply (bytes_to_overwrite Tsh root_bytes 16 v_root root_bytes_length).
    forward_if.
    { forward. Exists (Int.repr 21). fold root_part. entailer!.
      split; [discriminate |]. intros valid. apply answer_is in valid. contradiction. }
    { forward. Exists Int.zero. fold root_part. entailer!. } }
  forward_if; [| exfalso; apply H; reflexivity].
  unfold view_of. forward.
  { entailer!. rep_lia. }
  fold (view_of signature height signature_pointer). forward. detail_forgotten detail_share detail.
  forward. Exists (Int.repr 20). fold root_part. entailer!. rewrite valid_is. split; discriminate.
Qed.
