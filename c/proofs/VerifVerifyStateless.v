(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The path without state in C (src/verify.h): the root that a signature leads to, compared with that of the public key,
   as in slh_dsa_verify of the BIP. *)

Require Import VST.floyd.proofauto.
From ShrincsC Require Import library.
From ShrincsProofsC Require Import SpecificationSha256 SpecificationHashes SpecificationStateful SpecificationStateless
  SpecificationVerify ProgramSha256 ProgramStandardLibrary ProgramStream ProgramTweakable ProgramMessageDigest
  ProgramSignature ProgramVerify ProgramFors ProgramHypertree ProgramStatelessDigest ProgramStatelessSignature
  ProgramVerifyStateless HashFacts VerifStream VerifDigest VerifTweakable VerifMessageDigest VerifChains StatefulFacts
  VerifSignature VerifVerify VerifHypertree VerifStatelessDigest.
Local Open Scope Z_scope.

Lemma stateless_digest_length : forall randomizer pk_seed sl_root message,
  Zlength (stateless_digest_bytes randomizer pk_seed sl_root message) = 32.
Proof.
  intros. unfold stateless_digest_bytes, stateless_message_digest, bytes_of. rewrite Zlength_map, Zlength_correct.
  unfold sha256, digest_bytes. cbn [flat_map]. rewrite !length_app. unfold big_endian.
  rewrite !length_map, !length_rev, !length_seq. reflexivity.
Qed.

Lemma tweakable_hash_size : forall pk_seed address input, Zlength (bytes_of (tweakable_hash pk_seed address input)) = 16.
Proof.
  intros. unfold tweakable_hash, bytes_of. rewrite Zlength_map, Zlength_correct, length_firstn.
  unfold sha256, digest_bytes. cbn [flat_map]. rewrite !length_app. unfold big_endian.
  rewrite !length_map, !length_rev, !length_seq. reflexivity.
Qed.

Lemma fors_public_key_length : forall key, Zlength (fors_public_key key) = 16.
Proof. intros. apply tweakable_hash_size. Qed.

(* The root of the hypertree is that of its last tree: a hash. *)
Lemma hypertree_root_length : forall pk_seed layers fors_key tree_index leaf_index,
  Zlength (hypertree_root_bytes pk_seed layers fors_key tree_index leaf_index) = 16.
Proof.
  intros. unfold hypertree_root_bytes. cbn [hypertree_layers hypertree_root].
  unfold xmss_public_key_from_signature at 1. cbn [seq xmss_tree_height fold_left]. apply tweakable_hash_size.
Qed.

Lemma body_verify_stateless : semax_body Vprog ProgramVerifyStateless.Gprog f_shrincs_verify_stateless
  verify_stateless_spec.
Proof.
  start_function. rename H into key_length, H0 into signature_length, H1 into short_context, H2 into short_message.
  set (root_part := (offset_val 32 public_key_pointer, key_share, stateful_root_of public_key) : message_part).
  assert_PROP (isptr signature_pointer /\ isptr public_key_pointer) as somewhere by (unfold bytes_at; entailer!).
  destruct somewhere as [signature_somewhere key_somewhere].
  unfold stateless_view_at. Intros.
  assert_PROP (field_compatible t_stateless_signature (DOT _fors_trees) view) as view_fits by entailer!.
  assert (seed_length : Zlength (seed_of public_key) = 16) by (unfold seed_of; rewrite Zlength_sublist; lia).
  assert (root_length : Zlength (stateless_root_of public_key) = 16) by (unfold stateless_root_of; rewrite Zlength_sublist; lia).
  assert (other_length : Zlength (stateful_root_of public_key) = 16) by (unfold stateful_root_of; rewrite Zlength_sublist; lia).
  assert (randomizer_length : Zlength (randomizer_of signature) = 16) by (unfold randomizer_of; rewrite Zlength_sublist; lia).
  assert_PROP (field_compatible t_tweakable_hash [] hashes) as hashes_fit
    by (sep_apply (hashes_somewhere Tsh (seed_of public_key) hashes); entailer!).
  forward. forward.
  assert (seed_place : force_val (sem_binary_operation' Oadd (tptr tuchar) tuint public_key_pointer (Vint (Int.repr 0)))
      = public_key_pointer) by (destruct public_key_pointer; try contradiction; simpl; rewrite Ptrofs.mul_zero, Ptrofs.add_zero; reflexivity).
  rewrite seed_place. clear seed_place.
  forward. forward. forward. forward.
  assert (root_place : force_val (sem_binary_operation' Oadd (tptr tuchar) tuint public_key_pointer (Vint (Int.repr 16)))
      = offset_val 16 public_key_pointer) by (destruct public_key_pointer; try contradiction; reflexivity).
  change (force_val (sem_add_ptr_int tuchar Unsigned public_key_pointer (Vint (Int.repr 16))))
    with (force_val (sem_binary_operation' Oadd (tptr tuchar) tuint public_key_pointer (Vint (Int.repr 16)))).
  rewrite root_place. clear root_place.
  (* The randomizer is in the signature. *)
  rewrite (bytes_cut_in_three signature_share signature 1 17) by lia. Intros.
  fold (randomizer_of signature).
  set (randomizer_part := (offset_val 1 signature_pointer, signature_share, randomizer_of signature) : message_part).
  set (seed_part := (public_key_pointer, key_share, seed_of public_key) : message_part).
  set (goal_part := (offset_val 16 public_key_pointer, key_share, stateless_root_of public_key) : message_part).
  rewrite hashes_opened. Intros.
  assert (parts_there : (bytes_at signature_share (randomizer_of signature) (offset_val 1 signature_pointer)
      * bytes_at key_share (seed_of public_key) public_key_pointer
      * bytes_at key_share (stateless_root_of public_key) (offset_val 16 public_key_pointer))%logic
      = parts_at [randomizer_part; seed_part; goal_part]).
  { cbn [parts_at part_share part_bytes part_pointer fst snd randomizer_part seed_part goal_part].
    rewrite !part_with_bytes by lia. rewrite sepcon_emp, sepcon_assoc. reflexivity. }
  sep_apply (derives_refl' _ _ parts_there).
  assert (bound_length : 48 + Zlength (bound_bytes (Zlength (part_bytes context)) [context; root_part; message]) < 2 ^ 61).
  { unfold bound_bytes, bound_header. cbn [map concat]. rewrite app_nil_r, !Zlength_app, !Zlength_cons, Zlength_nil.
    change (part_bytes root_part) with (stateful_root_of public_key). lia. }
  forward_call (engine_of hashes, v_digest_key, bound, v_digest, Tsh, Tsh, Tsh, Tsh, randomizer_part, seed_part, goal_part,
    [context; root_part; message], Zlength (part_bytes context), gv).
  { entailer!. simpl. unfold engine_of. rewrite field_address_offset by auto with field_compatible. reflexivity. }
  { repeat constructor; assumption. }
  remember (stateless_digest_bytes (part_bytes randomizer_part) (part_bytes seed_part) (part_bytes goal_part) _) as digest
    eqn: digest_is.
  assert (digest_length : Zlength digest = 32) by (rewrite digest_is; apply stateless_digest_length).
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
  forward_call (v_fields, v_digest, Tsh, Tsh, digest).
  assert (tree_range : 0 <= tree_index_of digest < 2 ^ 36) by (apply Z.mod_pos_bound; reflexivity).
  assert (pair_range : 0 <= key_pair_of digest < 2 ^ 9) by (apply Z.mod_pos_bound; reflexivity).
  change (2 ^ 36) with 68719476736 in tree_range. change (2 ^ 9) with 512 in pair_range.
  unfold digest_fields_at. forward. forward. forward. forward.
  assert_PROP (field_compatible t_digest_fields [] v_fields) as fields_fit by entailer!.
  change (Int.zero_ext 8 (Int.repr 0)) with (Int.repr 0).
  fold (prefix_at Tsh 0 (tree_index_of digest) v_bottom_tree).
  (* The ten trees. *)
  assert (fors_length : Zlength (fors_part digest) = 17) by (unfold fors_part; rewrite Zlength_sublist; lia).
  rewrite digest_fields_cut, <- (bytes_of_length Tsh (fors_part digest) 17) by exact fors_length. Intros.
  rewrite (bytes_cut_in_three signature_share signature 17 2257) by lia. Intros.
  fold (fors_signature_of signature).
  assert (fors_signature_length : Zlength (fors_signature_of signature) = 2240)
    by (unfold fors_signature_of; rewrite Zlength_sublist; lia).
  rewrite (field_at_data_at view_share t_stateless_signature (DOT _fors_trees)).
  change (data_at view_share (nested_field_type t_stateless_signature (DOT _fors_trees)) _ _)
    with (fors_trees_at view_share (offset_val 17 signature_pointer)
      (field_address t_stateless_signature (DOT _fors_trees) view)).
  remember (chosen_key public_key signature digest) as key eqn: key_is.
  assert (key_good : good_fors_key key).
  { rewrite key_is. unfold good_fors_key, chosen_key.
    cbn [key_layer key_tree key_pair key_seed key_digest key_signature].
    change (2 ^ 64) with 18446744073709551616. change (2 ^ 32) with 4294967296. repeat split; assumption || lia. }
  forward_call (hashes, v_fors_public_key, field_address t_stateless_signature (DOT _fors_trees) view,
    fors_digest_in v_fields, v_bottom_tree, offset_val 17 signature_pointer, Tsh, Tsh, view_share, Tsh, Tsh,
    signature_share, key, gv).
  { rewrite key_is. cbn [key_pair chosen_key]. entailer!. simpl. unfold fors_digest_in.
    rewrite !field_address_offset by auto with field_compatible. reflexivity. }
  { rewrite key_is. unfold chosen_key. cbn [key_layer key_tree key_seed key_digest key_signature]. cancel. }
  assert (key_parts : key_seed key = seed_of public_key /\ key_digest key = fors_part digest /\ key_layer key = 0
      /\ key_tree key = tree_index_of digest /\ key_signature key = fors_signature_of signature)
    by (rewrite key_is; repeat split; reflexivity).
  destruct key_parts as (seed_is & fors_part_is & layer_is & tree_is & fors_signature_is).
  rewrite seed_is, fors_part_is, layer_is, tree_is, fors_signature_is.
  assert (signature_again : bytes_at signature_share (sublist 0 17 signature) signature_pointer
      * bytes_at signature_share (fors_signature_of signature) (offset_val 17 signature_pointer)
      * bytes_at signature_share (sublist 2257 (Zlength signature) signature) (offset_val 2257 signature_pointer)
      |-- bytes_at signature_share signature signature_pointer)
    by (rewrite (bytes_cut_in_three signature_share signature 17 2257) by lia; apply derives_refl).
  sep_apply signature_again. clear signature_again.
  forward. forward.
  (* The five layers. *)
  rewrite (bytes_cut_in_three signature_share signature 2257 5777) by lia. Intros. fold (layers_of signature).
  assert (layers_length : Zlength (layers_of signature) = 3520) by (unfold layers_of; rewrite Zlength_sublist; lia).
  pose proof (fors_public_key_length key) as fors_key_length.
  forward_call (hashes, v_root, view, v_fors_public_key, offset_val 2257 signature_pointer, Tsh, Tsh, view_share, Tsh,
    signature_share, seed_of public_key, layers_of signature, fors_public_key key, tree_index_of digest,
    key_pair_of digest, gv).
  assert (reached_is : hypertree_root_bytes (seed_of public_key) (layers_of signature) (fors_public_key key)
      (tree_index_of digest) (key_pair_of digest) = root_reached public_key signature digest)
    by (rewrite key_is; reflexivity).
  rewrite reached_is.
  assert (reached_length : Zlength (root_reached public_key signature digest) = 16)
    by (unfold root_reached; apply hypertree_root_length).
  remember (root_reached public_key signature digest) as reached eqn: reached_from.
  assert (signature_again : bytes_at signature_share (sublist 0 2257 signature) signature_pointer
      * bytes_at signature_share (layers_of signature) (offset_val 2257 signature_pointer)
      * bytes_at signature_share (sublist 5777 (Zlength signature) signature) (offset_val 5777 signature_pointer)
      |-- bytes_at signature_share signature signature_pointer)
    by (rewrite (bytes_cut_in_three signature_share signature 2257 5777) by lia; apply derives_refl).
  sep_apply signature_again. clear signature_again.
  assert (valid_is : stateless_signature_is_valid public_key signature (bound_to context root_part message)
      = same_bytes (byte_values reached) (byte_values (stateless_root_of public_key)))
    by (rewrite reached_from, digest_is; reflexivity).
  (* What stays on the stack is forgotten. *)
  sep_apply (bytes_to_overwrite Tsh digest 32 v_digest digest_length).
  sep_apply (bytes_to_overwrite Tsh (fors_public_key key) 16 v_fors_public_key fors_key_length).
  unfold digest_key_at. sep_apply (data_at_data_at_ Tsh t_digest_key (part_pointer randomizer_part,
    (part_pointer seed_part, part_pointer goal_part)) v_digest_key).
  unfold prefix_at. sep_apply (data_at_data_at_ Tsh t_address_prefix (Vint (Int.repr 0),
    Vlong (Int64.repr (tree_index_of digest))) v_bottom_tree).
  assert (fields_forgotten : bytes_at Tsh (fors_part digest) (fors_digest_in v_fields)
      * field_at Tsh t_digest_fields (DOT _tree_index) (Vlong (Int64.repr (tree_index_of digest))) v_fields
      * field_at Tsh t_digest_fields (DOT _leaf_index) (Vint (Int.repr (key_pair_of digest))) v_fields
      * spacer Tsh 17 24 v_fields * spacer Tsh 36 40 v_fields |-- data_at_ Tsh t_digest_fields v_fields).
  { rewrite (bytes_of_length Tsh (fors_part digest) 17), <- digest_fields_cut by exact fors_length.
    apply data_at_data_at_. }
  sep_apply fields_forgotten. clear fields_forgotten.
  assert (trees_again : fors_trees_at view_share (offset_val 17 signature_pointer)
        (field_address t_stateless_signature (DOT _fors_trees) view)
      |-- field_at view_share t_stateless_signature (DOT _fors_trees)
        (fors_pointers (offset_val 17 signature_pointer)) view)
    by (rewrite (field_at_data_at view_share t_stateless_signature (DOT _fors_trees)); apply derives_refl).
  sep_apply trees_again. clear trees_again.
  forward_call (v_root, offset_val 16 public_key_pointer, Tsh, key_share, reached, stateless_root_of public_key).
  { rewrite reached_length. entailer!. }
  Intros answer. rename H into answer_is. rewrite (same_bytes_or_not reached), <- valid_is in answer_is.
  sep_apply (bytes_to_overwrite Tsh reached 16 v_root reached_length).
  forward_if.
  { forward. Exists (Int.repr 22). fold root_part. unfold stateless_view_at. entailer!.
    split; [discriminate |]. intros valid. apply answer_is in valid. contradiction. }
  forward. Exists Int.zero. fold root_part. unfold stateless_view_at. entailer!.
Qed.
