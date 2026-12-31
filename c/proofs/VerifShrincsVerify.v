(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The public function shrincs_verify of the C library: whatever the signature, it answers SHRINCS_OK exactly when
   shrincs_verify of the BIP accepts. *)

Require Import VST.floyd.proofauto.
From ShrincsC Require Import library.
From ShrincsProofsC Require Import SpecificationSha256 SpecificationHashes SpecificationStateful SpecificationStateless
  SpecificationVerify ProgramIndexes ProgramSha256 ProgramStandardLibrary ProgramStream ProgramTweakable
  ProgramMessageDigest ProgramChains ProgramWotsC ProgramTrees ProgramSignature ProgramVerify ProgramFors
  ProgramHypertree ProgramStatelessDigest ProgramStatelessSignature ProgramVerifyStateless ProgramShrincsVerify
  HashFacts BigEndian Cells VerifStream VerifDigest VerifAddresses VerifTweakable VerifMessageDigest VerifChains
  StatefulFacts VerifSignature VerifVerify VerifHypertree VerifVerifyStateless.
Local Open Scope Z_scope.

(* ---- shrincs_verify of the BIP, on bytes ---- *)

Lemma size_of_bytes : forall bytes, size (byte_values bytes) = Zlength bytes.
Proof. intros. unfold size. rewrite byte_values_length, Zlength_correct. reflexivity. Qed.

Lemma slice_of_byte_values : forall bytes first last, (first <= last)%nat -> Z.of_nat last <= Zlength bytes ->
  slice (byte_values bytes) first last = byte_values (sublist (Z.of_nat first) (Z.of_nat last) bytes).
Proof.
  intros bytes first last ordered inside. unfold slice, sublist.
  rewrite byte_values_skipn, byte_values_firstn, skipn_firstn_comm, !Nat2Z.id. reflexivity.
Qed.

Lemma one_byte_number : forall value, 0 <= value < 256 -> big_endian 1 value = byte_values [Byte.repr value].
Proof.
  intros value small. unfold big_endian, byte_values. cbn [seq rev app map]. change (256 ^ Z.of_nat 0) with 1.
  rewrite Z.div_1_r, Z.mod_small, Byte.unsigned_repr by rep_lia. reflexivity.
Qed.

Lemma stateful_digest_is_bytes : forall randomizer pk_seed sf_root height index message,
  stateful_message_digest (byte_values randomizer) (byte_values pk_seed) (byte_values sf_root) height index
    (byte_values message)
  = byte_values (stateful_digest_bytes randomizer pk_seed sf_root height index message).
Proof.
  intros. unfold stateful_digest_bytes, stateful_message_digest.
  rewrite <- (byte_values_of_big_endian 1 height), <- (byte_values_of_big_endian 8 index), <- !byte_values_app.
  rewrite <- byte_values_of_digest, <- !byte_values_app, <- byte_values_of_digest, bytes_of_byte_values. reflexivity.
Qed.

(* The bytes the message is bound to, as the BIP writes them. *)
Lemma bound_message_of_the_bip : forall context root message, Zlength (part_bytes context) <= 255 ->
  big_endian 1 0 ++ big_endian 1 (size (byte_values (part_bytes context))) ++ byte_values (part_bytes context)
    ++ byte_values (part_bytes root) ++ byte_values (part_bytes message)
  = byte_values (bound_to context root message).
Proof.
  intros context root message short. pose proof (Zlength_nonneg (part_bytes context)).
  rewrite size_of_bytes, !one_byte_number by lia. unfold bound_to, bound_bytes, bound_header. cbn [map concat].
  rewrite app_nil_r, <- !byte_values_app. reflexivity.
Qed.

Lemma stateful_path_of_the_bip : forall message signature context root public_key, Zlength (part_bytes context) <= 255 ->
  Zlength public_key = 48 -> 0 < Zlength signature -> height_of signature < 255 ->
  part_bytes root = stateless_root_of public_key ->
  verify_stateful (byte_values (part_bytes message)) (byte_values signature) (byte_values (part_bytes context))
    (byte_values (seed_of public_key)) (byte_values (stateless_root_of public_key)) (byte_values (stateful_root_of public_key))
  = (well_formed signature (height_of signature)
     && stateful_signature_is_valid public_key signature (height_of signature) (bound_to context root message))%bool.
Proof.
  intros message signature context root public_key short whole some_bytes stateful root_is.
  set (height := height_of signature) in *.
  assert (height_range : 0 <= height < 255) by (unfold height, height_of in *; rep_lia).
  assert (first_byte : Z.of_nat (nth 0 (byte_values signature) 0%nat) = height).
  { destruct signature as [| first others]; [rewrite Zlength_nil in some_bytes; lia |]. cbn [byte_values map nth].
    unfold height, height_of. rewrite Znth_0_cons. rewrite Z2Nat.id by rep_lia. reflexivity. }
  unfold verify_stateful. rewrite first_byte, !size_of_bytes. change (fxmss_height - height) with (255 - height).
  pose proof (index_size_range height height_range) as size_range.
  assert (header_is : header_size height = 17 + leaf_index_size (255 - height)) by reflexivity.
  unfold well_formed.
  destruct (Z.ltb_spec (Zlength signature) 548) as [too_short | long_enough].
  { destruct (Z.leb_spec 548 (Zlength signature)); [lia | reflexivity]. }
  destruct (Z.leb_spec 548 (Zlength signature)); [| lia].
  destruct (Z.ltb_spec 4615 (Zlength signature)) as [too_long | short_enough].
  { destruct (Z.leb_spec (Zlength signature) 4615); [lia | reflexivity]. }
  destruct (Z.leb_spec (Zlength signature) 4615); [| lia]. cbn [orb andb].
  assert (header_place : Z.of_nat (17 + Z.to_nat (leaf_index_size (255 - height))) = header_size height) by lia.
  assert (index_there : slice (byte_values signature) 17 (17 + Z.to_nat (leaf_index_size (255 - height)))
      = byte_values (sublist 17 (header_size height) signature)).
  { rewrite slice_of_byte_values by lia. rewrite header_place. reflexivity. }
  rewrite index_there. change (from_bytes (byte_values (sublist 17 (header_size height) signature)))
    with (leaf_index_of signature height).
  assert (tree_there : skipn (17 + Z.to_nat (leaf_index_size (255 - height))) (byte_values signature)
      = byte_values (tree_part signature height)).
  { rewrite <- byte_values_skipn. unfold tree_part, sublist. rewrite (firstn_all2 signature) by (rewrite Zlength_correct; lia).
    do 2 f_equal. lia. }
  rewrite tree_there, size_of_bytes.
  assert (tree_length : Zlength (tree_part signature height) = Zlength signature - header_size height)
    by (unfold tree_part; rewrite Zlength_sublist; lia).
  rewrite tree_length.
  assert (digest_there : stateful_message_digest (slice (byte_values signature) 1 17) (byte_values (seed_of public_key))
        (byte_values (stateful_root_of public_key)) height (leaf_index_of signature height)
        (big_endian 1 0 ++ big_endian 1 (Zlength (part_bytes context)) ++ byte_values (part_bytes context)
          ++ byte_values (stateless_root_of public_key) ++ byte_values (part_bytes message))
      = byte_values (stateful_digest_bytes (randomizer_of signature) (seed_of public_key) (stateful_root_of public_key)
          height (leaf_index_of signature height) (bound_to context root message))).
  { rewrite slice_of_byte_values by lia. change (sublist (Z.of_nat 1) (Z.of_nat 17) signature) with (randomizer_of signature).
    rewrite <- (size_of_bytes (part_bytes context)), <- root_is, (bound_message_of_the_bip context root message short).
    apply stateful_digest_is_bytes. }
  rewrite digest_there. unfold stateful_signature_is_valid, root_of, index_fits.
  set (reached := fxmss_public_key_from_signature _ _ _ _ _).
  destruct (Z.eqb_spec (Zlength signature - header_size height) (514 + (255 - height) * 16)),
    (Z.eqb_spec (Zlength signature) (header_size height + 514 + 16 * (255 - height))); try lia;
    destruct (Z.ltb_spec (255 - height) 32), (Z.leb_spec 32 (255 - height)); try lia;
    destruct (Z.leb_spec (2 ^ (255 - height)) (leaf_index_of signature height)),
      (Z.ltb_spec (leaf_index_of signature height) (2 ^ (255 - height))); try lia; reflexivity.
Qed.

(* What the path without state computes is made of bytes. *)
Lemma stateless_digest_is_bytes : forall randomizer pk_seed sl_root message,
  stateless_message_digest (byte_values randomizer) (byte_values pk_seed) (byte_values sl_root) (byte_values message)
  = byte_values (stateless_digest_bytes randomizer pk_seed sl_root message).
Proof. intros. unfold stateless_digest_bytes, stateless_message_digest. symmetry. apply digest_is_bytes. Qed.

Lemma fors_key_is_bytes : forall key,
  fors_public_key_from_signature (byte_values (key_signature key)) (byte_values (key_digest key)) (byte_values (key_seed key))
    (key_layer key) (key_tree key) (key_pair key) = byte_values (fors_public_key key).
Proof. intros. unfold fors_public_key, fors_public_key_from_signature. symmetry. apply tweakable_hash_is_bytes. Qed.

Lemma hypertree_root_is_bytes : forall pk_seed layers fors_key tree_index leaf_index,
  hypertree_root (byte_values layers) (byte_values pk_seed) hypertree_layers 0 (byte_values fors_key) tree_index leaf_index
  = byte_values (hypertree_root_bytes pk_seed layers fors_key tree_index leaf_index).
Proof.
  intros. unfold hypertree_root_bytes. cbn [hypertree_layers hypertree_root].
  unfold xmss_public_key_from_signature at 1 6. cbn [seq xmss_tree_height fold_left].
  symmetry. apply tweakable_hash_is_bytes.
Qed.

(* A signature without state: its first byte, then the signature of SLH-DSA. *)
Lemma stateless_path_of_the_bip : forall message first others context root public_key, Zlength (part_bytes context) <= 255 ->
  Zlength public_key = 48 -> part_bytes root = stateful_root_of public_key ->
  slh_dsa_verify (byte_values (stateful_root_of public_key) ++ byte_values (part_bytes message)) (byte_values others)
    (byte_values (part_bytes context)) (byte_values (seed_of public_key)) (byte_values (stateless_root_of public_key))
  = ((Zlength (first :: others) =? 5777)
     && stateless_signature_is_valid public_key (first :: others) (bound_to context root message))%bool.
Proof.
  intros message first others context root public_key short whole root_is. unfold slh_dsa_verify.
  change (Z.of_nat (length (byte_values others))) with (size (byte_values others)). rewrite size_of_bytes, Zlength_cons.
  destruct (Z.eqb_spec (Zlength others) 5776), (Z.eqb_spec (Z.succ (Zlength others)) 5777); try lia; [| reflexivity].
  cbn [negb andb].
  change (Z.of_nat (length (byte_values (part_bytes context)))) with (size (byte_values (part_bytes context))).
  rewrite <- root_is, (bound_message_of_the_bip context root message short).
  assert (last_place : Z.of_nat 5776 = 5776) by (vm_compute; reflexivity).
  rewrite (slice_of_byte_values others 0 16), (slice_of_byte_values others 16 2256), (slice_of_byte_values others 2256 5776) by lia.
  rewrite last_place, stateless_digest_is_bytes. clear last_place.
  set (digest := stateless_digest_bytes _ _ _ _).
  assert (digest_length : Zlength digest = 32) by apply stateless_digest_length.
  rewrite !(slice_of_byte_values digest) by lia.
  (* The same bytes, counted from the first one of the signature. *)
  assert (after_the_first : forall low high, 0 <= low -> low <= high ->
      sublist low high others = sublist (low + 1) (high + 1) (first :: others)).
  { intros low high low_first ordered. change (first :: others) with ([first] ++ others).
    rewrite sublist_app2 by (rewrite Zlength_cons, Zlength_nil; lia). rewrite Zlength_cons, Zlength_nil. f_equal; lia. }
  rewrite (after_the_first (Z.of_nat 16) (Z.of_nat 2256)), (after_the_first (Z.of_nat 2256) 5776) by lia.
  assert (randomizer_there : sublist (Z.of_nat 0) (Z.of_nat 16) others = randomizer_of (first :: others))
    by (rewrite after_the_first by lia; reflexivity).
  unfold stateless_signature_is_valid. rewrite <- randomizer_there. fold digest.
  change (from_bytes (byte_values (sublist (Z.of_nat 17) (Z.of_nat 22) digest)) mod 2 ^ 36) with (tree_index_of digest).
  change (from_bytes (byte_values (sublist (Z.of_nat 22) (Z.of_nat 24) digest)) mod 2 ^ Z.of_nat xmss_tree_height)
    with (key_pair_of digest).
  pose proof (fors_key_is_bytes (chosen_key public_key (first :: others) digest)) as key_is.
  cbn [chosen_key key_layer key_tree key_pair key_seed key_digest key_signature] in key_is.
  change (sublist (Z.of_nat 16 + 1) (Z.of_nat 2256 + 1) (first :: others)) with (fors_signature_of (first :: others)).
  change (sublist (Z.of_nat 2256 + 1) (5776 + 1) (first :: others)) with (layers_of (first :: others)).
  change (sublist (Z.of_nat 0) (Z.of_nat 17) digest) with (fors_part digest).
  rewrite key_is, hypertree_root_is_bytes. reflexivity.
Qed.

(* ---- Every signature ---- *)

(* The root of the other path, which the message is bound to. *)
Definition other_root_of (public_key signature : list byte) : list byte :=
  if takes_stateless_path signature then stateful_root_of public_key else stateless_root_of public_key.

Definition leads_to_its_root (public_key signature bound : list byte) : bool :=
  if takes_stateless_path signature then stateless_signature_is_valid public_key signature bound
  else stateful_signature_is_valid public_key signature (height_of signature) bound.

Lemma valid_of_the_bip : forall message signature context root public_key,
  part_bytes root = other_root_of public_key signature ->
  is_valid (part_bytes message) signature (part_bytes context) public_key
  = ((Zlength (part_bytes context) <=? 255) && (Zlength public_key =? 48) && (is_readable signature
     && leads_to_its_root public_key signature (bound_to context root message)))%bool.
Proof.
  intros message signature context root public_key root_is. unfold is_valid, shrincs_verify.
  rewrite !size_of_bytes.
  destruct (Z.ltb_spec 255 (Zlength (part_bytes context))), (Z.leb_spec (Zlength (part_bytes context)) 255); try lia. cbn [andb].
  destruct (Z.eqb_spec (Zlength public_key) 48) as [whole | wrong]; [| reflexivity]. cbn [negb andb].
  rewrite !slice_of_byte_values by lia.
  change (sublist (Z.of_nat 0) (Z.of_nat 16) public_key) with (seed_of public_key).
  change (sublist (Z.of_nat 16) (Z.of_nat 32) public_key) with (stateless_root_of public_key).
  change (sublist (Z.of_nat 32) (Z.of_nat 48) public_key) with (stateful_root_of public_key).
  destruct signature as [| first others]; [reflexivity |].
  assert (some_bytes : 0 < Zlength (first :: others)) by (rewrite Zlength_cons; pose proof (Zlength_nonneg others); lia).
  assert (first_byte : Z.of_nat (Z.to_nat (Byte.unsigned first)) = height_of (first :: others))
    by (unfold height_of; rewrite Znth_0_cons, Z2Nat.id by rep_lia; reflexivity).
  unfold is_readable, leads_to_its_root, other_root_of in *.
  destruct (Z.eqb_spec (Zlength (first :: others)) 0); [lia |]. cbn [negb andb].
  cbn [byte_values map]. rewrite first_byte. change (height_of (first :: others) =? fxmss_height)
    with (takes_stateless_path (first :: others)).
  destruct (takes_stateless_path (first :: others)) eqn: path.
  - apply stateless_path_of_the_bip; assumption.
  - unfold takes_stateless_path in path. apply Z.eqb_neq in path.
    apply (stateful_path_of_the_bip message (first :: others) context root public_key); try assumption.
    unfold height_of in *. rep_lia.
Qed.

(* ---- The small functions ---- *)

Lemma body_engine_is_compiled : semax_body Vprog Gprog f_shrincs_engine_is_compiled engine_is_compiled_spec.
Proof.
  start_function. forward. entailer!. unfold portable_engine. change (Int.repr 0) with Int.zero.
  destruct (Int.eq engine Int.zero); reflexivity.
Qed.

Lemma body_verify_input_lengths : semax_body Vprog Gprog f_shrincs_verify_input_lengths verify_input_lengths_spec.
Proof.
  start_function. rename H into message_range, H0 into context_range, H1 into key_range.
  assert (longest_there : Int64.unsigned (Int64.sub (Int64.shl (Int64.repr 1) (Int64.repr 61))
      (Int64.repr (Int.unsigned (Int.repr 384)))) = longest_message) by reflexivity.
  assert (allowed : lengths_allowed message_length context_length key_length = true
      <-> message_length <= longest_message /\ context_length <= 255 /\ key_length = 48).
  { unfold lengths_allowed. rewrite !andb_true_iff, !Z.leb_le, Z.eqb_eq. tauto. }
  forward_if.
  { rewrite longest_there, Int64.unsigned_repr in H by rep_lia. forward. detail_forgotten detail_share detail. forward.
    Exists (Int.repr 1). entailer!. rewrite allowed. split; [discriminate | lia]. }
  rewrite longest_there, Int64.unsigned_repr in H by rep_lia.
  forward_if.
  { forward. detail_forgotten detail_share detail. forward. Exists (Int.repr 2). entailer!. rewrite allowed.
    split; [discriminate |]. change (Int.unsigned (Int.repr 255)) with 255 in H0. lia. }
  change (Int.unsigned (Int.repr 255)) with 255 in H0.
  forward_if.
  { forward. detail_forgotten detail_share detail. forward. Exists (Int.repr 3). entailer!. rewrite allowed.
    split; [discriminate |]. intros (_ & _ & whole). exfalso. rewrite whole in H1. apply H1. reflexivity. }
  forward. Exists Int.zero. entailer!. rewrite allowed. split; [| reflexivity]. intros _.
  apply Int64.same_if_eq in H1. change (Int.unsigned (Int.repr (3 * 16))) with 48 in H1.
  apply repr_inj_unsigned64 in H1; rep_lia.
Qed.

(* The bytes set to zero by memset are cells of the object again. *)
Lemma object_set_to_zero : forall memory_share type count bytes pointer, sizeof type = count -> 0 <= count ->
  Zlength bytes = count -> field_compatible type [] pointer ->
  bytes_at memory_share bytes pointer |-- data_at_ memory_share type pointer.
Proof.
  intros memory_share type count bytes pointer size_is nonnegative whole fits.
  rewrite (cells_of_an_object memory_share type count) by assumption. apply bytes_to_overwrite. exact whole.
Qed.

Lemma body_detail_to_fill : semax_body Vprog Gprog f_shrincs_detail_to_fill detail_to_fill_spec.
Proof.
  start_function. unfold optional_at.
  destruct (Val.eq detail nullval) as [none | given].
  - subst detail. forward_if (temp _t'1 unused).
    + discriminate.
    + forward. entailer!.
    + forward. assert_PROP (field_compatible t_error_detail [] unused) as fits by entailer!.
      rewrite (cells_of_an_object Tsh t_error_detail 40) by (reflexivity || lia || assumption).
      forward_call (unused, Tsh, Byte.zero, 40).
      sep_apply (object_set_to_zero Tsh t_error_detail 40 (Zrepeat Byte.zero 40) unused eq_refl ltac:(lia) eq_refl fits).
      forward.
  - assert_PROP (field_compatible t_error_detail [] detail) as fits by entailer!.
    assert (somewhere : isptr detail) by exact (proj1 fits).
    forward_if (temp _t'1 detail).
    + forward. entailer!.
    + contradiction.
    + forward. rewrite (cells_of_an_object detail_share t_error_detail 40) by (reflexivity || lia || assumption).
      forward_call (detail, detail_share, Byte.zero, 40).
      sep_apply (object_set_to_zero detail_share t_error_detail 40 (Zrepeat Byte.zero 40) detail eq_refl ltac:(lia) eq_refl fits).
      forward. unfold optional_at. destruct (Val.eq detail nullval); [contradiction |]. cancel.
Qed.

(* ---- The view of a signature ---- *)

(* The view field by field: which path, then the view of each path. *)
Lemma view_cut : forall view_share view,
  data_at_ view_share t_signature_view view
  = (field_at_ view_share t_signature_view (DOT _kind) view * spacer view_share 4 8 view
     * field_at_ view_share t_signature_view (DOT _stateless) view
     * field_at_ view_share t_signature_view (DOT _stateful) view)%logic.
Proof.
  intros. unfold data_at_, field_at_ at 1. set (nothing := default_val _).
  unfold_field_at (field_at view_share t_signature_view [] nothing view).
  unfold nothing, field_at_. rewrite !sepcon_assoc. reflexivity.
Qed.

Lemma stateful_part : forall view_share view, field_at_ view_share t_signature_view (DOT _stateful) view
  = data_at_ view_share t_stateful_signature (stateful_of view).
Proof. intros. rewrite field_at__data_at_. reflexivity. Qed.

Lemma stateless_part : forall view_share view, field_at_ view_share t_signature_view (DOT _stateless) view
  = data_at_ view_share t_stateless_signature (stateless_of view).
Proof. intros. rewrite field_at__data_at_. reflexivity. Qed.

(* What was written for the path without state, forgotten. *)
Lemma stateless_view_forgotten : forall view_share pointer view,
  stateless_view_at view_share pointer view |-- data_at_ view_share t_stateless_signature view.
Proof.
  intros. unfold stateless_view_at.
  assert (whole : (field_at view_share t_stateless_signature (DOT _randomizer) (offset_val 1 pointer) view
      * field_at view_share t_stateless_signature (DOT _fors_trees) (fors_pointers (offset_val 17 pointer)) view
      * field_at view_share t_stateless_signature (DOT _layers) (layer_pointers (offset_val 2257 pointer)) view)%logic
      = data_at view_share t_stateless_signature (offset_val 1 pointer, (fors_pointers (offset_val 17 pointer),
          layer_pointers (offset_val 2257 pointer))) view).
  { unfold_data_at (data_at view_share t_stateless_signature _ view). cbn [fst snd]. rewrite sepcon_assoc. reflexivity. }
  rewrite whole. apply data_at_data_at_.
Qed.

(* A view that has served. *)
Lemma view_forgotten : forall view_share signature pointer view,
  signature_view_at view_share signature pointer view |-- data_at_ view_share t_signature_view view.
Proof.
  intros. unfold signature_view_at, path_view_at. rewrite view_cut, stateful_part, stateless_part.
  destruct (takes_stateless_path signature).
  - sep_apply (stateless_view_forgotten view_share pointer (stateless_of view)). cancel.
  - cancel.
Qed.

Lemma body_decode_signature : semax_body Vprog Gprog f_shrincs_decode_signature decode_signature_spec.
Proof.
  start_function. rename H into length_small.
  set (bytes := part_bytes signature) in *. pose proof (Zlength_nonneg bytes) as length_low.
  assert_PROP (field_compatible t_signature_view [] view) as view_fits by entailer!.
  forward_if.
  { (* Nothing at all. *)
    change Int64.zero with (Int64.repr 0) in H. apply repr_inj_unsigned64 in H; [| rep_lia | rep_lia].
    assert (not_readable : is_readable bytes = false) by (unfold is_readable; rewrite H; reflexivity).
    forward. Exists (Int.repr 10). rewrite not_readable. entailer!. split; discriminate. }
  assert (some_bytes : 0 < Zlength bytes) by (destruct (Z.eq_dec (Zlength bytes) 0) as [none | some]; [| lia];
    exfalso; apply H; rewrite none; reflexivity).
  clear H.
  assert (height_range : 0 <= height_of bytes <= 255) by (unfold height_of in *; rep_lia).
  cbn [parts_at]. fold bytes. rewrite (part_with_bytes (part_share signature) bytes) by lia. Intros.
  assert_PROP (isptr (part_pointer signature)) as signature_somewhere by (unfold bytes_at; entailer!).
  unfold bytes_at. forward.
  { entailer!. simpl. rewrite Int.unsigned_repr by rep_lia. rep_lia. }
  rewrite Znth_map by lia. fold (bytes_at (part_share signature) bytes (part_pointer signature)).
  forward.
  assert (first_byte : Int.zero_ext 8 (Int.repr (Byte.unsigned (Znth 0 bytes))) = Int.repr (height_of bytes))
    by (apply zero_ext_inrange; simpl; rewrite Int.unsigned_repr by rep_lia; rep_lia).
  unfold Vubyte at 1. rewrite first_byte.
  assert (readable_is : is_readable bytes
      = if takes_stateless_path bytes then Zlength bytes =? 5777 else well_formed bytes (height_of bytes)).
  { unfold is_readable. destruct (Z.eqb_spec (Zlength bytes) 0); [lia | reflexivity]. }
  forward_if.
  { (* Without state. *)
    assert (path : takes_stateless_path bytes = true) by (unfold takes_stateless_path; apply Z.eqb_eq; assumption).
    rewrite path in readable_is.
    forward_if.
    { match goal with wrong : _ <> Int64.repr ?length |- _ => change length with 5777 in wrong; rename wrong into wrong_length end.
      forward. forward. rewrite readable_is.
      destruct (Z.eqb_spec (Zlength bytes) 5777) as [right_length | _]; [exfalso; apply wrong_length; rewrite right_length; reflexivity |].
      detail_forgotten detail_share detail. Exists (Int.repr 11). cbn [parts_at]. fold bytes.
      rewrite (part_with_bytes (part_share signature) bytes) by lia. entailer!. split; discriminate. }
    match goal with right : Int64.eq _ (Int64.repr ?length) = true |- _ => change length with 5777 in right;
      apply Int64.same_if_eq, repr_inj_unsigned64 in right; [| rep_lia | rep_lia]; rename right into right_length end.
    rewrite view_cut, stateless_part. Intros. forward.
    forward_call (stateless_of view, part_pointer signature, view_share).
    { entailer!. simpl. unfold stateless_of. rewrite field_address_offset by auto with field_compatible. reflexivity. }
    forward. Exists Int.zero. rewrite readable_is, right_length, Z.eqb_refl. unfold signature_view_at, path_view_at, kind_of. rewrite path.
    cbn [parts_at]. fold bytes. rewrite (part_with_bytes (part_share signature) bytes) by lia. entailer!. split; reflexivity. }
  (* With state. *)
  assert (path : takes_stateless_path bytes = false) by (unfold takes_stateless_path; apply Z.eqb_neq; assumption).
  rewrite path in readable_is.
  rewrite view_cut, stateful_part. Intros. forward.
  forward_call (stateful_of view, part_pointer signature, detail, view_share, part_share signature, detail_share, bytes,
    height_of bytes).
  { entailer!. simpl. unfold stateful_of. rewrite field_address_offset by auto with field_compatible.
    change (Int.repr (height_of bytes)) with (Int.repr (Byte.unsigned (Znth 0 bytes))) at 1. rewrite first_byte. reflexivity. }
  Intros status. rename H0 into status_is.
  forward. Exists status. rewrite readable_is. cbn [parts_at]. fold bytes.
  rewrite (part_with_bytes (part_share signature) bytes) by lia.
  destruct (well_formed bytes (height_of bytes)).
  - unfold signature_view_at, path_view_at, kind_of. rewrite path. entailer!.
  - rewrite view_cut, stateful_part. entailer!.
Qed.

(* ---- The whole verification ---- *)

(* The bytes the message is bound to do not say where the root is. *)
Lemma bound_wherever : forall context first_root second_root message, part_bytes first_root = part_bytes second_root ->
  bound_to context first_root message = bound_to context second_root message.
Proof. intros. unfold bound_to, bound_bytes. cbn [map concat]. rewrite H. reflexivity. Qed.

(* A bound message that has served: its structure, and the parts it pointed to. *)
Lemma bound_forgotten : forall context_length others bound, 0 <= context_length ->
  bound_message_at Tsh context_length others bound |-- data_at_ Tsh t_bound_message bound * parts_at others.
Proof.
  intros context_length others bound nonnegative. unfold bound_message_at, bound_parts. Intros. cbn [parts_at part_share part_bytes part_pointer fst snd].
  rewrite (part_with_bytes Tsh (bound_header context_length)) by discriminate.
  unfold bytes_at. change (Zlength (bound_header context_length)) with 2.
  set (header := map Vubyte (bound_header context_length)). set (spans := map span_of _).
  assert (whole : data_at Tsh (tarray t_byte_span 4) spans (spans_of bound) * spacer Tsh 2 8 bound
      * data_at Tsh (tarray tuchar 2) header (header_of bound) |-- data_at Tsh t_bound_message (header, spans) bound)
    by (rewrite bound_cut; cancel).
  sep_apply whole. sep_apply (data_at_data_at_ Tsh t_bound_message (header, spans) bound). cancel.
Qed.

Lemma stateful_field : forall view_share signature height pointer view,
  data_at view_share t_stateful_signature (view_of signature height pointer) (stateful_of view)
  = field_at view_share t_signature_view (DOT _stateful) (view_of signature height pointer) view.
Proof. intros. rewrite field_at_data_at. reflexivity. Qed.

Lemma hashes_forgotten : forall pk_seed hashes, hashes_at Tsh pk_seed hashes |-- data_at_ Tsh t_tweakable_hash hashes.
Proof. intros. unfold hashes_at. Intros engine compressions. apply data_at_data_at_. Qed.

Lemma body_verify_internal : semax_body Vprog Gprog f_shrincs_verify_internal verify_internal_spec.
Proof.
  start_function. rename H into inputs.
  unfold four_inputs in inputs. rewrite !Forall_cons_iff in inputs.
  destruct inputs as ((message_readable & message_small) & (signature_readable & signature_small)
    & (context_readable & context_small) & (key_readable & key_small) & _).
  set (key_bytes := part_bytes public_key) in *. set (signature_bytes := part_bytes signature) in *.
  pose proof (Zlength_nonneg (part_bytes message)) as message_low. pose proof (Zlength_nonneg (part_bytes context)) as context_low.
  pose proof (Zlength_nonneg key_bytes) as key_low.
  set (height := height_of signature_bytes) in *.
  (* The root of the other path is at byte 32 of the public key, or at byte 16. *)
  set (stateful_root := (offset_val 32 (part_pointer public_key), part_share public_key, stateful_root_of key_bytes) : message_part).
  set (stateless_root := (offset_val 16 (part_pointer public_key), part_share public_key, stateless_root_of key_bytes) : message_part).
  set (other_root := if takes_stateless_path signature_bytes then stateful_root else stateless_root).
  assert (other_root_is : part_bytes other_root = other_root_of key_bytes signature_bytes)
    by (unfold other_root, other_root_of; destruct (takes_stateless_path signature_bytes); reflexivity).
  set (leads_to_the_root := leads_to_its_root key_bytes signature_bytes (bound_to context other_root message)).
  assert (answer_is : Zlength (part_bytes message) <= longest_message
        /\ is_valid (part_bytes message) signature_bytes (part_bytes context) key_bytes = true
      <-> lengths_allowed (Zlength (part_bytes message)) (Zlength (part_bytes context)) (Zlength key_bytes) = true
          /\ is_readable signature_bytes = true /\ leads_to_the_root = true).
  { rewrite (valid_of_the_bip message signature_bytes context other_root key_bytes other_root_is).
    unfold lengths_allowed. rewrite !andb_true_iff, !Z.leb_le. tauto. }
  (* The lengths. *)
  rewrite <- seq_assoc.
  forward_call (Zlength (part_bytes message), Zlength (part_bytes context), Zlength key_bytes, detail, detail_share).
  Intros length_status. rename H into length_status_is.
  forward. forward_if.
  { change (Int.repr 0) with Int.zero in H. forward. Exists length_status. rewrite answer_is. entailer!. tauto. }
  assert (allowed : lengths_allowed (Zlength (part_bytes message)) (Zlength (part_bytes context)) (Zlength key_bytes) = true)
    by (apply length_status_is; exact H).
  clear H length_status_is. rewrite allowed in answer_is.
  unfold lengths_allowed in allowed. rewrite !andb_true_iff, !Z.leb_le, Z.eqb_eq in allowed.
  destruct allowed as ((message_allowed & context_allowed) & key_whole).
  (* The parts of the signature. *)
  assert (inputs_cut : parts_at [message; signature; context; public_key]
      = (parts_at [signature] * (part_at (part_share message) (part_bytes message) (part_pointer message)
         * (part_at (part_share context) (part_bytes context) (part_pointer context)
            * bytes_at (part_share public_key) key_bytes (part_pointer public_key))))%logic).
  { cbn [parts_at]. fold key_bytes. rewrite (part_with_bytes (part_share public_key) key_bytes) by lia.
    apply pred_ext; cancel. }
  rewrite inputs_cut. Intros.
  change (data_at_ Tsh (Tstruct _shrincs_signature_view noattr) v_view) with (data_at_ Tsh t_signature_view v_view).
  assert_PROP (field_compatible t_signature_view [] v_view) as view_fits by entailer!.
  rewrite <- seq_assoc.
  forward_call (v_view, detail, Tsh, detail_share, signature).
  Intros decode_status. rename H into decode_status_is. fold signature_bytes in decode_status_is |- *.
  forward. forward_if.
  { change (Int.repr 0) with Int.zero in H.
    assert (not_readable : is_readable signature_bytes = false)
      by (destruct (is_readable signature_bytes); [exfalso; apply H, decode_status_is; reflexivity | reflexivity]).
    rewrite not_readable in *. forward. Exists decode_status. rewrite answer_is, inputs_cut. entailer!. tauto. }
  assert (readable : is_readable signature_bytes = true) by (apply decode_status_is; exact H).
  clear H decode_status_is. rewrite readable in *.
  unfold is_readable in readable. rewrite andb_true_iff, negb_true_iff, Z.eqb_neq in readable.
  destruct readable as [some_bytes formed]. fold height in formed.
  assert (height_range : 0 <= height <= 255) by (unfold height, height_of in *; rep_lia).
  assert_PROP (isptr (part_pointer public_key)) as key_somewhere by (unfold bytes_at; entailer!).
  (* The key of the hashes. *)
  assert (seed_length : Zlength (seed_of key_bytes) = 16) by (unfold seed_of; rewrite Zlength_sublist; lia).
  rewrite (key_cut (part_share public_key) key_bytes (part_pointer public_key) key_whole). Intros.
  change (data_at_ Tsh (Tstruct _shrincs_tweakable_hash noattr) v_hashes) with (data_at_ Tsh t_tweakable_hash v_hashes).
  forward_call (v_hashes, part_pointer public_key, Tsh, part_share public_key, engine, seed_of key_bytes, gv).
  forward. unfold signature_view_at. Intros. forward.
  forward_if (EX path_status : int,
    PROP (path_status = Int.zero <-> leads_to_the_root = true)
    LOCAL (temp _path_status (Vint path_status); lvar _bound (Tstruct _shrincs_bound_message noattr) v_bound;
           lvar _hashes (Tstruct _shrincs_tweakable_hash noattr) v_hashes;
           lvar _view (Tstruct _shrincs_signature_view noattr) v_view; gvars gv; temp _verified verified;
           temp _detail detail)
    SEP (hashes_at Tsh (seed_of key_bytes) v_hashes;
         bytes_at (part_share public_key) (seed_of key_bytes) (part_pointer public_key); constants_in_memory gv;
         initial_state_in_memory gv; stateless_zeros_in_memory gv;
         field_at Tsh t_signature_view (DOT _kind) (Vint (Int.repr (kind_of signature_bytes))) v_view; spacer Tsh 4 8 v_view;
         path_view_at Tsh signature_bytes (part_pointer signature) v_view;
         parts_at [signature]; data_at_ detail_share t_error_detail detail; data_at_ Tsh t_bound_message v_bound;
         part_at (part_share message) (part_bytes message) (part_pointer message);
         part_at (part_share context) (part_bytes context) (part_pointer context);
         bytes_at (part_share public_key) (stateless_root_of key_bytes) (offset_val 16 (part_pointer public_key));
         bytes_at (part_share public_key) (stateful_root_of key_bytes) (offset_val 32 (part_pointer public_key));
         data_at_ verified_share t_verified verified))%assert.
  { (* Without state: the message is bound to the root of the signatures with state. *)
    assert (path : takes_stateless_path signature_bytes = true)
      by (unfold kind_of in H; destruct (takes_stateless_path signature_bytes); [reflexivity | discriminate]).
    clear H. unfold path_view_at. rewrite path in *.
    unfold leads_to_the_root, leads_to_its_root, other_root in *. clear leads_to_the_root other_root. rewrite path in *.
    apply Z.eqb_eq in formed.
    assert (root_there : (part_at (part_share context) (part_bytes context) (part_pointer context)
          * bytes_at (part_share public_key) (stateful_root_of key_bytes) (offset_val 32 (part_pointer public_key))
          * part_at (part_share message) (part_bytes message) (part_pointer message))%logic
        = parts_at [context; stateful_root; message]).
    { cbn [parts_at]. change (part_share stateful_root) with (part_share public_key).
      change (part_bytes stateful_root) with (stateful_root_of key_bytes).
      change (part_pointer stateful_root) with (offset_val 32 (part_pointer public_key)).
      rewrite (part_with_bytes _ (stateful_root_of key_bytes)) by (unfold stateful_root_of; rewrite Zlength_sublist by lia; lia).
      apply pred_ext; cancel. }
    Intros. sep_apply (derives_refl' _ _ root_there).
    change (data_at_ Tsh (Tstruct _shrincs_bound_message noattr) v_bound) with (data_at_ Tsh t_bound_message v_bound).
    forward_call (v_bound, Tsh, context, stateful_root, message).
    { change (part_bytes stateful_root) with (stateful_root_of key_bytes). unfold stateful_root_of. rewrite Zlength_sublist; lia. }
    cbn [parts_at]. fold signature_bytes. rewrite (part_with_bytes (part_share signature) signature_bytes) by exact some_bytes.
    Intros.
    forward_call (v_hashes, stateless_of v_view, v_bound, part_pointer public_key, part_pointer signature, Tsh,
      part_share signature, part_share public_key, key_bytes, signature_bytes, context, message, gv).
    { entailer!. simpl. unfold stateless_of. rewrite field_address_offset by auto with field_compatible. reflexivity. }
    { unfold stateful_root. cancel. }
    Intros path_status. rename H into path_status_is. fold stateful_root in path_status_is |- *.
    sep_apply (bound_forgotten (Zlength (part_bytes context)) [context; stateful_root; message] v_bound context_low).
    rewrite <- root_there. Intros.
    forward. Exists path_status. cbn [parts_at]. fold signature_bytes.
    rewrite (part_with_bytes (part_share signature) signature_bytes) by exact some_bytes.
    unfold path_view_at. rewrite !path. entailer!. }
  { (* With state: it is bound to the root of the signatures without. *)
    assert (path : takes_stateless_path signature_bytes = false)
      by (unfold kind_of in H; destruct (takes_stateless_path signature_bytes); [exfalso; apply H; reflexivity | reflexivity]).
    clear H. unfold path_view_at. rewrite path in *.
    unfold leads_to_the_root, leads_to_its_root, other_root in *. clear leads_to_the_root other_root. rewrite path in *.
    fold height. fold height in answer_is.
    assert (height_low : 0 <= height < 255)
      by (pose proof path as not_last; unfold takes_stateless_path in not_last; apply Z.eqb_neq in not_last; fold height in not_last; lia).
    assert (root_there : (part_at (part_share context) (part_bytes context) (part_pointer context)
          * bytes_at (part_share public_key) (stateless_root_of key_bytes) (offset_val 16 (part_pointer public_key))
          * part_at (part_share message) (part_bytes message) (part_pointer message))%logic
        = parts_at [context; stateless_root; message]).
    { cbn [parts_at]. change (part_share stateless_root) with (part_share public_key).
      change (part_bytes stateless_root) with (stateless_root_of key_bytes).
      change (part_pointer stateless_root) with (offset_val 16 (part_pointer public_key)).
      rewrite (part_with_bytes _ (stateless_root_of key_bytes)) by (unfold stateless_root_of; rewrite Zlength_sublist by lia; lia).
      apply pred_ext; cancel. }
    Intros. sep_apply (derives_refl' _ _ root_there).
    change (data_at_ Tsh (Tstruct _shrincs_bound_message noattr) v_bound) with (data_at_ Tsh t_bound_message v_bound).
    forward_call (v_bound, Tsh, context, stateless_root, message).
    { change (part_bytes stateless_root) with (stateless_root_of key_bytes). unfold stateless_root_of. rewrite Zlength_sublist; lia. }
    cbn [parts_at]. fold signature_bytes. rewrite (part_with_bytes (part_share signature) signature_bytes) by exact some_bytes.
    Intros.
    forward_call (v_hashes, stateful_of v_view, v_bound, part_pointer public_key, detail, part_pointer signature, Tsh,
      detail_share, part_share signature, part_share public_key, key_bytes, signature_bytes, height, context, message, gv).
    { entailer!. simpl. unfold stateful_of. rewrite field_address_offset by auto with field_compatible. reflexivity. }
    { unfold stateless_root. cancel. }
    Intros path_status. rename H into path_status_is. fold stateless_root in path_status_is |- *.
    sep_apply (bound_forgotten (Zlength (part_bytes context)) [context; stateless_root; message] v_bound context_low).
    rewrite <- root_there. Intros.
    forward. Exists path_status. cbn [parts_at]. fold signature_bytes.
    rewrite (part_with_bytes (part_share signature) signature_bytes) by exact some_bytes.
    unfold path_view_at. rewrite !path. entailer!. }
  Intros path_status. rename H into path_status_is.
  (* Everything back in its place, whatever the answer. *)
  assert (key_again : bytes_at (part_share public_key) (seed_of key_bytes) (part_pointer public_key)
      * bytes_at (part_share public_key) (stateless_root_of key_bytes) (offset_val 16 (part_pointer public_key))
      * bytes_at (part_share public_key) (stateful_root_of key_bytes) (offset_val 32 (part_pointer public_key))
      |-- bytes_at (part_share public_key) key_bytes (part_pointer public_key))
    by (rewrite <- key_cut by exact key_whole; apply derives_refl).
  sep_apply key_again. clear key_again.
  pose proof (view_forgotten Tsh signature_bytes (part_pointer signature) v_view) as view_again. unfold signature_view_at in view_again.
  forward_if.
  { change (Int.repr 0) with Int.zero in H.
    sep_apply (hashes_forgotten (seed_of key_bytes) v_hashes). sep_apply view_again.
    forward. Exists path_status. rewrite answer_is, inputs_cut. entailer!. tauto. }
  assert (accepted : leads_to_the_root = true) by (apply path_status_is; exact H). clear H path_status_is.
  (* What is told of an accepted signature: its path, the height of its leaf or zero, and what it cost. *)
  forward. forward. forward.
  set (told_height := if takes_stateless_path signature_bytes then 0 else height).
  forward_if (temp _t'5 (Vint (Int.repr told_height))).
  { assert (path : takes_stateless_path signature_bytes = false)
      by (unfold kind_of in H; destruct (takes_stateless_path signature_bytes); [discriminate | reflexivity]).
    clear H. unfold path_view_at. rewrite path. rewrite path in formed. fold height. Intros.
    rewrite stateful_field. unfold view_of. forward.
    { entailer!. rep_lia. }
    fold (view_of signature_bytes height (part_pointer signature)). rewrite <- stateful_field.
    forward. unfold path_view_at. rewrite path. entailer!. unfold told_height. rewrite path. reflexivity. }
  { assert (path : takes_stateless_path signature_bytes = true)
      by (unfold kind_of in H; destruct (takes_stateless_path signature_bytes); [reflexivity | exfalso; apply H; reflexivity]).
    clear H. forward. unfold told_height. rewrite path. entailer!. }
  forward. unfold hashes_at. Intros engine_used compressions. forward. forward.
  sep_apply (data_at_data_at_ Tsh t_tweakable_hash ((Vint engine_used, Vlong compressions),
    stored_words (seeded_state (seed_of key_bytes))) v_hashes).
  sep_apply view_again.
  match goal with |- context [data_at verified_share t_verified ?told verified] =>
    sep_apply (data_at_data_at_ verified_share t_verified told verified) end.
  forward. Exists Int.zero. rewrite answer_is, inputs_cut. entailer!. tauto.
Qed.

(* ---- The public function ---- *)

Lemma body_shrincs_verify : semax_body Vprog Gprog f_shrincs_verify shrincs_verify_spec.
Proof.
  start_function. rename H into inputs.
  change (data_at_ Tsh (Tstruct _shrincs_error_detail noattr) v_unused_detail)
    with (data_at_ Tsh t_error_detail v_unused_detail).
  change (data_at_ Tsh (Tstruct _shrincs_verified noattr) v_unused_verified)
    with (data_at_ Tsh t_verified v_unused_verified).
  rewrite <- seq_assoc.
  forward_call (detail, v_unused_detail, detail_share).
  forward.
  forward_call engine.
  (* The caller's outputs, or those of the stack. *)
  pose (target := if Val.eq detail nullval then v_unused_detail else detail).
  pose (target_share := if Val.eq detail nullval then Tsh else detail_share).
  assert (target_there : optional_at detail_share t_error_detail detail * data_at_ Tsh t_error_detail v_unused_detail
      |-- data_at_ target_share t_error_detail target
          * (data_at_ target_share t_error_detail target
             -* optional_at detail_share t_error_detail detail * data_at_ Tsh t_error_detail v_unused_detail)).
  { unfold optional_at, target, target_share. destruct (Val.eq detail nullval);
      cancel; apply -> wand_sepcon_adjoint; cancel. }
  assert (target_writable : writable_share target_share) by (unfold target_share; destruct (Val.eq detail nullval); auto).
  change (if Val.eq detail nullval then v_unused_detail else detail) with target.
  destruct (Int.eq engine portable_engine) eqn: which_engine.
  { apply Int.same_if_eq in which_engine. subst engine.
    forward_if; [discriminate |]. clear H.
    pose (told := if Val.eq verified nullval then v_unused_verified else verified).
    pose (told_share := if Val.eq verified nullval then Tsh else verified_share).
    assert (told_there : optional_at verified_share t_verified verified * data_at_ Tsh t_verified v_unused_verified
        |-- data_at_ told_share t_verified told
            * (data_at_ told_share t_verified told
               -* optional_at verified_share t_verified verified * data_at_ Tsh t_verified v_unused_verified)).
    { unfold optional_at, told, told_share. destruct (Val.eq verified nullval);
        cancel; apply -> wand_sepcon_adjoint; cancel. }
    assert (told_writable : writable_share told_share) by (unfold told_share; destruct (Val.eq verified nullval); auto).
    forward_if (temp _t'3 told).
    { clear H. unfold optional_at at 2. destruct (Val.eq verified nullval) as [none | given].
      - subst verified. entailer!.
      - change (Vlong (Int64.repr 0)) with nullval. apply denote_tc_test_eq_split; auto with valid_pointer. }
    { forward. entailer!. unfold told. destruct (Val.eq verified nullval); [contradiction | reflexivity]. }
    { forward. entailer!. }
    forward.
    sep_apply target_there. sep_apply told_there. Intros.
    forward_call (portable_engine, message, signature, context, public_key, told, target, told_share, target_share, gv).
    Intros status. rename H into status_is.
    sep_apply (modus_ponens_wand (data_at_ told_share t_verified told)).
    sep_apply (modus_ponens_wand (data_at_ target_share t_error_detail target)).
    forward. Exists status. entailer!. tauto. }
  forward_if; [| exfalso; apply H; reflexivity].
  forward. Exists (Int.repr 7). entailer!. split; [discriminate |]. intros (is_portable & _). exfalso.
  rewrite is_portable, Int.eq_true in which_engine. discriminate.
Qed.
