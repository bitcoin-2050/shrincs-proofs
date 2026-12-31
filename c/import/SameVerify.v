(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The verification of BIP 363 as Rocq reads it from Lean, and the one that the C is proved against: the same answer
   for the same bytes. *)

From Stdlib Require Import List ZArith Lia Bool.
From ShrincsProofsC Require Import SpecificationBase2b SpecificationIndexes SpecificationSha256 SpecificationAddresses
  SpecificationHashes SpecificationStateful SpecificationStateless SpecificationVerify.
Require Import ImportSpecification SameNumbers SameSpecification SameSha256.
Import ListNotations.
Local Open Scope nat_scope.

(* ---- Tests ---- *)

Lemma both_is : forall left right, truth (Bool_and left right) = truth left && truth right.
Proof. destruct left, right; reflexivity. Qed.
Lemma one_is : forall left right, truth (Bool_or left right) = truth left || truth right.
Proof. destruct left, right; reflexivity. Qed.

Lemma choice_is : forall (source target : Type) (convert : source -> target) test yes no,
  convert (cond source test yes no) = if truth test then convert yes else convert no.
Proof. destruct test; reflexivity. Qed.

Lemma same_same_bytes : forall left right,
  truth (ShrincsProofs_Export_sameBytes left right) = same_bytes (numbers left) (numbers right).
Proof.
  unfold same_bytes. induction left as [| first others same]; intros [| first' others']; try reflexivity.
  change (ShrincsProofs_Export_sameBytes (List_cons_inst1 _ first others) (List_cons_inst1 _ first' others'))
    with (Bool_and (Nat_beq first first') (ShrincsProofs_Export_sameBytes others others')).
  rewrite both_is, same_beq, same. cbn [list_of].
  destruct (Nat.eqb_spec (number first) (number first')) as [equal | different].
  - rewrite equal. cbn [andb].
    destruct (list_eq_dec Nat.eq_dec (numbers others) (numbers others')) as [equal' | different'],
      (list_eq_dec Nat.eq_dec (number first' :: numbers others) (number first' :: numbers others')) as [whole |
        not_whole];
      try reflexivity; [rewrite equal' in not_whole; contradiction | injection whole as whole; contradiction].
  - cbn [andb]. destruct (list_eq_dec _ _ _) as [whole | _]; [injection whole as whole _; contradiction | reflexivity].
Qed.

(* ---- The hashes ---- *)

Lemma same_tweakable_hash : forall pk_seed address input,
  numbers (ShrincsProofs_Export_tweakableHash pk_seed address input)
  = tweakable_hash (numbers pk_seed) (numbers address) (numbers input).
Proof.
  intros. unfold ShrincsProofs_Export_tweakableHash, tweakable_hash. rewrite same_take, same_sha256. into_rocq.
  rewrite same_zeros. into_rocq. rewrite <- !app_assoc. reflexivity.
Qed.

Lemma same_grind_hash : forall pk_seed address digest counter,
  numbers (ShrincsProofs_Export_grindHash pk_seed address digest counter)
  = grind_hash (numbers pk_seed) (numbers address) (numbers digest) (integer counter).
Proof.
  intros. unfold ShrincsProofs_Export_grindHash, grind_hash. rewrite same_take, same_sha256. into_rocq.
  rewrite !same_zeros, same_take, same_big_endian. into_rocq. rewrite <- !app_assoc. reflexivity.
Qed.

Lemma same_stateful_digest : forall randomizer pk_seed sf_root height index message,
  numbers (ShrincsProofs_Export_statefulMessageDigest randomizer pk_seed sf_root height index message)
  = stateful_message_digest (numbers randomizer) (numbers pk_seed) (numbers sf_root) (integer height) (integer index)
      (numbers message).
Proof.
  intros. unfold ShrincsProofs_Export_statefulMessageDigest, stateful_message_digest. cbv zeta.
  rewrite same_sha256. into_rocq. rewrite same_sha256. into_rocq. rewrite !same_big_endian. into_rocq.
  rewrite <- !app_assoc. reflexivity.
Qed.

Lemma same_stateless_digest : forall randomizer pk_seed sl_root message,
  numbers (ShrincsProofs_Export_statelessMessageDigest randomizer pk_seed sl_root message)
  = stateless_message_digest (numbers randomizer) (numbers pk_seed) (numbers sl_root) (numbers message).
Proof.
  intros. unfold ShrincsProofs_Export_statelessMessageDigest, stateless_message_digest.
  rewrite same_sha256. into_rocq. rewrite same_sha256, same_zeros. into_rocq. rewrite <- !app_assoc. reflexivity.
Qed.

(* ---- Chains and climbs ---- *)

Lemma fold_from : forall (state : Type) (function : state -> nat -> state) start count held,
  fold_left function (seq start count) held = fold_left (fun held step => function held (start + step)) (seq 0 count)
    held.
Proof.
  intros state function start count held. induction count as [| count same]; [reflexivity |].
  rewrite !seq_S, !fold_left_app, same. reflexivity.
Qed.

Lemma same_walk : forall pk_seed address_of address_of' value start stop,
  (forall step, numbers (address_of step) = address_of' (number step)) ->
  numbers (ShrincsProofs_Export_walkChain pk_seed address_of value start stop)
  = fold_left (fun value step => tweakable_hash (numbers pk_seed) (address_of' step) value)
      (seq (number start) (number stop - number start)) (numbers value).
Proof.
  intros pk_seed address_of address_of' value start stop same_address_of. unfold ShrincsProofs_Export_walkChain.
  rewrite fold_from.
  rewrite (same_foldl _ _ _ _ numbers number _
    (fun held step => tweakable_hash (numbers pk_seed) (address_of' (number start + step)) held)).
  - rewrite same_range, sub_is. reflexivity.
  - intros held step. rewrite same_tweakable_hash, same_address_of, add_is. reflexivity.
Qed.

Lemma same_value_at : forall bytes place,
  numbers (ShrincsProofs_Export_valueAt bytes place) = value_at (numbers bytes) (number place).
Proof. intros. unfold ShrincsProofs_Export_valueAt, value_at. rewrite same_slice. into_rocq. reflexivity. Qed.

Lemma same_ordered_children : forall index node sibling,
  numbers (ShrincsProofs_Export_orderedChildren index node sibling)
  = ordered_children (integer index) (numbers node) (numbers sibling).
Proof.
  intros. unfold ShrincsProofs_Export_orderedChildren, ordered_children. rewrite choice_is, same_beq, !append_is.
  into_rocq. destruct (Nat.eqb_spec (number index mod 2) 0) as [even | odd], (Z.eqb_spec (integer index mod 2) 0) as
    [even' | odd'];
    try reflexivity; exfalso.
  - apply odd'. change 2%Z with (Z.of_nat 2). rewrite <- Nat2Z.inj_mod, even. reflexivity.
  - apply odd. apply Nat2Z.inj. rewrite Nat2Z.inj_mod. exact even'.
Qed.

Lemma ancestor_is : forall index level, Z.of_nat (number index / 2 ^ level) = (integer index / 2 ^ Z.of_nat level)%Z.
Proof. intros. rewrite Nat2Z.inj_div, Nat2Z.inj_pow. reflexivity. Qed.

Lemma same_climb : forall pk_seed address_of address_of' index path leaf height,
  (forall level, numbers (address_of level) = address_of' (number level)) ->
  numbers (ShrincsProofs_Export_climbPath pk_seed address_of index path leaf height)
  = fold_left (fun node level => tweakable_hash (numbers pk_seed) (address_of' level)
      (ordered_children (integer index / 2 ^ Z.of_nat level) node (value_at (numbers path) level)))
      (seq 0 (number height)) (numbers leaf).
Proof.
  intros pk_seed address_of address_of' index path leaf height same_address_of. unfold ShrincsProofs_Export_climbPath.
  rewrite (same_foldl _ _ _ _ numbers number _ (fun node level => tweakable_hash (numbers pk_seed) (address_of' level)
      (ordered_children (integer index / 2 ^ Z.of_nat level) node (value_at (numbers path) level)))).
  - rewrite same_range. reflexivity.
  - intros node level. rewrite same_tweakable_hash, same_address_of, same_ordered_children, same_value_at. into_rocq.
    rewrite ancestor_is. reflexivity.
Qed.

(* A piece of a piece. *)
Lemma slice_of_slice : forall bytes first last first' last', first + last' <= last ->
  slice (slice bytes first last) first' last' = slice bytes (first + first') (first + last').
Proof.
  intros bytes first last first' last' inside. unfold slice.
  rewrite skipn_firstn_comm, skipn_skipn, firstn_firstn. f_equal; [lia |]. f_equal. lia.
Qed.

Lemma slice_after : forall bytes first first' last', slice (skipn first bytes) first' last' = slice bytes (first +
    first') (first + last').
Proof. intros. unfold slice. rewrite skipn_skipn. f_equal; [lia |]. f_equal. lia. Qed.

(* ---- The path with state ---- *)

Lemma same_indexes : forall pk_seed digest height index counter,
  numbers (ShrincsProofs_Export_wotsCIndexes pk_seed digest height index counter)
  = base2b (grind_hash (numbers pk_seed) (wots_c_grind_address (integer height) (integer index)) (numbers digest)
      (integer counter)) 4 32.
Proof.
  intros. unfold ShrincsProofs_Export_wotsCIndexes. rewrite same_base2b, same_grind_hash.
  unfold ShrincsProofs_Spec_wotsCGrindAddress. rewrite same_address. into_rocq. reflexivity.
Qed.

(* A map over a range, for functions that agree inside it. *)
Lemma same_map_range : forall (target target' : Type) (convert : target -> target') function function' count,
  (forall place, number place < number count -> convert (function place) = function' (number place)) ->
  list_of convert (List_map_inst3 _ _ function (List_range count)) = map function' (seq 0 (number count)).
Proof.
  intros target target' convert function function' count same_function. rewrite <- same_range.
  assert (all_inside : forall place, In place (numbers (List_range count)) -> place < number count)
    by (intros place inside; rewrite same_range in inside; apply in_seq in inside; lia).
  induction (List_range count) as [| first others same]; [reflexivity |]. cbn [list_of map] in *.
  rewrite <- same_function by (apply all_inside; left; reflexivity).
  rewrite <- same by (intros place inside; apply all_inside; right; exact inside). reflexivity.
Qed.

Lemma same_place_at : forall values place,
  number (ShrincsProofs_Export_wordAt values place) = nth (number place) (numbers values) 0.
Proof.
  induction values as [| first others same]; intros place; [destruct (number place); reflexivity |].
  destruct place as [| place]; [reflexivity | exact (same place)].
Qed.

Lemma same_wots_c_key : forall signature indexes pk_seed height index,
  numbers (ShrincsProofs_Export_wotsCPublicKey (ShrincsProofs_Spec_slice signature
      (OfNat_ofNat_inst1 Lean.Nat (lean_number 2) (instOfNatNat (lean_number 2)))
      (OfNat_ofNat_inst1 Lean.Nat (lean_number 514) (instOfNatNat (lean_number 514)))) indexes pk_seed height index)
  = let chain_tips := map (fun chain =>
      wots_c_chain_iter (slice (slice (numbers signature) 0 514) (2 + chain * 16) (2 + (chain + 1) * 16))
        (nth chain (numbers indexes) 0) chain_last_index (numbers pk_seed) (integer height) (integer index) chain)
      (seq 0 wots_c_chains) in
    tweakable_hash (numbers pk_seed) (wots_c_public_key_address (integer height) (integer index)) (concat chain_tips).
Proof.
  intros signature indexes pk_seed height index. unfold ShrincsProofs_Export_wotsCPublicKey. cbv zeta.
  rewrite same_tweakable_hash. f_equal.
  - unfold ShrincsProofs_Spec_wotsCPublicKeyAddress. rewrite same_address. into_rocq. reflexivity.
  - rewrite same_flatten. f_equal.
    rewrite (same_map_range _ _ numbers _ (fun chain =>
      wots_c_chain_iter (slice (slice (numbers signature) 0 514) (2 + chain * 16) (2 + (chain + 1) * 16))
        (nth chain (numbers indexes) 0) chain_last_index (numbers pk_seed) (integer height) (integer index) chain)).
    + into_rocq. reflexivity.
    + intros chain inside. revert inside. into_rocq. intros inside.
      rewrite (same_walk _ _ (fun step => wots_c_hash_address (integer height) (integer index) (integer chain) (Z.of_nat
        step))).
      * unfold wots_c_chain_iter. rewrite same_place_at, same_value_at, same_slice. into_rocq. unfold value_at.
        rewrite !slice_of_slice by lia. cbn [Nat.add]. unfold chain_last_index. do 2 f_equal.
      * intros step. unfold ShrincsProofs_Spec_wotsCHashAddress. rewrite same_address. into_rocq. reflexivity.
Qed.

Lemma fold_with : forall (state element : Type) (function function' : state -> element -> state) elements start,
  (forall held element, function held element = function' held element) ->
  fold_left function elements start = fold_left function' elements start.
Proof.
  intros state element function function' elements start same_function. revert start.
  induction elements as [| first others same]; intros start; [reflexivity |]. cbn [fold_left]. rewrite same_function.
  apply same.
Qed.

Lemma same_stateful_root : forall leaf_index leaf_height signature digest pk_seed root, number leaf_height <= 255 ->
  truth (ShrincsProofs_Export_leadsToStatefulRoot leaf_index leaf_height signature digest pk_seed root)
  = match fxmss_public_key_from_signature (integer leaf_index) (integer leaf_height) (numbers signature) (numbers
    digest)
      (numbers pk_seed) with
    | Some reached => same_bytes reached (numbers root)
    | None => false
    end.
Proof.
  intros leaf_index leaf_height signature digest pk_seed root height_low.
  unfold ShrincsProofs_Export_leadsToStatefulRoot. cbv zeta. rewrite both_is, same_beq, same_index_sum, same_indexes.
  rewrite same_from_bytes, same_slice. into_rocq.
  unfold fxmss_public_key_from_signature, wots_c_public_key_from_signature, wots_c_map_digest,
    wots_c_constant_sum_indexes.
  rewrite (slice_of_slice (numbers signature) 0 514 0 2) by lia. cbv zeta. cbn [Nat.add].
  change chain_bits with 4. change wots_c_chains with 32. change wots_c_constant_sum with 240.
  set (indexes := base2b _ 4 32). destruct (index_sum indexes =? 240) eqn: enough; [| reflexivity].
  cbn [andb option_map].
  rewrite same_same_bytes. f_equal.
  rewrite (same_climb _ _ (fun level => fxmss_tree_address (integer leaf_height + Z.of_nat level + 1)
    (integer leaf_index / 2 ^ Z.of_nat level / 2))).
  - unfold fxmss_climb. into_rocq. rewrite same_drop. into_rocq.
    replace (Z.to_nat (fxmss_height - integer leaf_height)) with (255 - number leaf_height) by (unfold fxmss_height;
      lia).
    match goal with |- fold_left _ _ (numbers ?key) = _ => replace (numbers key) with
      (tweakable_hash (numbers pk_seed) (wots_c_public_key_address (integer leaf_height) (integer leaf_index))
        (concat (map (fun chain => wots_c_chain_iter (slice (slice (numbers signature) 0 514) (2 + chain * 16) (2 +
          (chain + 1) * 16))
          (nth chain indexes 0) chain_last_index (numbers pk_seed) (integer leaf_height) (integer leaf_index) chain)
            (seq 0 32)))) end.
    + apply fold_with. intros node level. unfold fxmss_parent, ordered_children, value_at. cbv zeta.
      destruct (_ =? 0)%Z; reflexivity.
    + symmetry. etransitivity; [apply same_wots_c_key |]. cbv zeta. rewrite same_indexes, same_from_bytes, same_slice.
      into_rocq. reflexivity.
  - intros level. unfold ShrincsProofs_Spec_fxmssTreeAddress. rewrite same_address. into_rocq.
    rewrite !Nat2Z.inj_add, Nat2Z.inj_div, ancestor_is. reflexivity.
Qed.

Lemma same_index_size : forall depth, number (ShrincsProofs_Export_leafIndexSize depth) = Z.to_nat (leaf_index_size
    (integer depth)).
Proof.
  intros depth. unfold ShrincsProofs_Export_leafIndexSize, leaf_index_size. into_rocq. rewrite choice_is, same_ble.
  into_rocq.
  apply Nat2Z.inj. rewrite Z2Nat.id by (apply Z.div_pos; lia). rewrite Nat2Z.inj_div. change (Z.of_nat 8) with 8%Z.
  f_equal.
  destruct (Nat.leb_spec (number depth) 32); lia.
Qed.

Lemma size_is : forall bytes, Z.of_nat (number (List_length_inst1 _ bytes)) = size (numbers bytes).
Proof. intros. rewrite (same_length _ _ number). reflexivity. Qed.

Theorem same_verify_stateful : forall message signature context pk_seed sl_root sf_root,
  nth 0 (numbers signature) 0 <= 255 ->
  truth (ShrincsProofs_Export_verifyStateful message signature context pk_seed sl_root sf_root)
  = verify_stateful (numbers message) (numbers signature) (numbers context) (numbers pk_seed) (numbers sl_root) (numbers
    sf_root).
Proof.
  intros message signature context pk_seed sl_root sf_root first_low.
  unfold ShrincsProofs_Export_verifyStateful, ShrincsProofs_Export_isWellFormed, verify_stateful. cbv zeta.
  set (height := ShrincsProofs_Export_wordAt signature _).
  assert (height_is : number height = nth 0 (numbers signature) 0)
    by (unfold height; rewrite same_place_at; into_rocq; reflexivity).
  rewrite <- height_is in *. clearbody height.
  set (depth := HSub_hSub_inst7 _ _ _ _ _ height).
  assert (depth_is : integer depth = (fxmss_height - integer height)%Z)
    by (unfold depth, fxmss_height; into_rocq; lia).
  clearbody depth.
  set (index_size := ShrincsProofs_Export_leafIndexSize depth).
  assert (index_size_is : number index_size = Z.to_nat (leaf_index_size (fxmss_height - integer height)))
    by (unfold index_size; rewrite same_index_size, depth_is; reflexivity).
  clearbody index_size.
  set (index := ShrincsProofs_Spec_fromBytes _).
  assert (index_is : integer index = from_bytes (slice (numbers signature) 17 (17 + number index_size)))
    by (unfold index; rewrite same_from_bytes, same_slice; into_rocq; reflexivity).
  clearbody index.
  rewrite !both_is, one_is, !same_ble, !same_beq, same_stateful_root by exact first_low.
  rewrite same_stateful_digest, !same_slice, !(same_length _ _ number), !same_drop. into_rocq.
  rewrite !same_big_endian, size_is. into_rocq. rewrite <- !app_assoc.
  rewrite <- index_size_is, <- index_is, <- depth_is.
  set (answer := match fxmss_public_key_from_signature _ _ _ _ _ with Some _ => _ | None => _ end).
  change (match fxmss_public_key_from_signature _ _ _ _ _ with Some _ => _ | None => _ end) with answer.
  clearbody answer.
  unfold size. set (whole := length (numbers signature)). set (rest := length (skipn _ _)).
  assert (reaches : (2 ^ integer depth)%Z = Z.of_nat (2 ^ number depth)) by (rewrite Nat2Z.inj_pow; reflexivity).
  rewrite reaches.
  destruct (Nat.leb_spec 548 whole), (Z.ltb_spec (Z.of_nat whole) 548); try lia; [| reflexivity].
  destruct (Nat.leb_spec whole 4615), (Z.ltb_spec 4615 (Z.of_nat whole)); try lia; [| reflexivity].
  destruct (Nat.leb_spec 32 (number depth)), (Z.ltb_spec (integer depth) 32); try lia;
    destruct (Nat.leb_spec (number index + 1) (2 ^ number depth)), (Z.leb_spec (Z.of_nat (2 ^ number depth)) (integer
      index));
    try lia; try reflexivity;
    destruct (Nat.eqb_spec rest (514 + number depth * 16)), (Z.eqb_spec (Z.of_nat rest) (514 + integer depth * 16)); try
      lia;
    reflexivity.
Qed.

(* ---- The path without state ---- *)

Lemma same_wots_tw_key : forall signature message pk_seed layer tree_address keypair_index,
  numbers (ShrincsProofs_Export_wotsTwPublicKey signature message pk_seed layer tree_address keypair_index)
  = wots_tw_public_key_from_signature (numbers signature) (numbers message) (numbers pk_seed) (integer layer)
      (integer tree_address) (integer keypair_index).
Proof.
  intros. unfold ShrincsProofs_Export_wotsTwPublicKey, wots_tw_public_key_from_signature. cbv zeta.
  rewrite same_tweakable_hash. f_equal.
  - unfold ShrincsProofs_Spec_wotsTwPublicKeyAddress. rewrite same_address. into_rocq. reflexivity.
  - rewrite same_flatten. f_equal.
    rewrite (same_map_range _ _ numbers _ (fun chain =>
      wots_tw_chain_iter (value_at (numbers signature) chain) (nth chain (wots_tw_message_to_indexes (numbers message))
        0)
        chain_last_index (numbers pk_seed) (integer layer) (integer tree_address) (integer keypair_index) chain)).
    + into_rocq. reflexivity.
    + intros chain _.
      rewrite (same_walk _ _ (fun step => wots_tw_hash_address (integer layer) (integer tree_address) (integer
        keypair_index)
        (integer chain) (Z.of_nat step))).
      * unfold wots_tw_chain_iter. rewrite same_place_at, same_value_at, same_message_indexes. into_rocq. reflexivity.
      * intros step. unfold ShrincsProofs_Spec_wotsTwHashAddress. rewrite same_address. into_rocq. reflexivity.
Qed.

Lemma next_level : forall level, Z.of_nat (level + 1) = (Z.of_nat level + 1)%Z.
Proof. intros. lia. Qed.

Lemma same_xmss_key : forall keypair_index signature message pk_seed layer tree_address,
  numbers (ShrincsProofs_Export_xmssPublicKey keypair_index signature message pk_seed layer tree_address)
  = xmss_public_key_from_signature (integer keypair_index) (numbers signature) (numbers message) (numbers pk_seed)
      (integer layer) (integer tree_address).
Proof.
  intros. unfold ShrincsProofs_Export_xmssPublicKey, xmss_public_key_from_signature. cbv zeta.
  rewrite (same_climb _ _ (fun level => xmss_tree_address (integer layer) (integer tree_address) (Z.of_nat level + 1)
    (integer keypair_index / 2 ^ (Z.of_nat level + 1)))).
  - rewrite same_wots_tw_key, !same_slice. into_rocq. reflexivity.
  - intros level. unfold ShrincsProofs_Spec_xmssTreeAddress. rewrite same_address. into_rocq.
    rewrite ancestor_is, next_level. reflexivity.
Qed.

Lemma same_hypertree_root : forall signature pk_seed count layer message tree_index leaf_index,
  numbers (ShrincsProofs_Export_hypertreeRoot signature pk_seed count layer message tree_index leaf_index)
  = hypertree_root (numbers signature) (numbers pk_seed) (number count) (number layer) (numbers message)
      (integer tree_index) (integer leaf_index).
Proof.
  intros signature pk_seed.
  induction count as [| count same]; intros layer message tree_index leaf_index; [reflexivity |].
  cbn [number hypertree_root]. cbv zeta.
  etransitivity; [apply same |].
  rewrite same_xmss_key, same_slice. into_rocq. rewrite Nat2Z.inj_div, Nat2Z.inj_mod, Nat2Z.inj_pow.
  replace (number layer + 1) with (S (number layer)) by lia. reflexivity.
Qed.

Lemma same_fors_tree_root : forall tree_signature pk_seed layer tree_address keypair_index tree_index,
  numbers (ShrincsProofs_Export_forsTreeRoot tree_signature pk_seed layer tree_address keypair_index tree_index)
  = fors_tree_root (numbers tree_signature) (numbers pk_seed) (integer layer) (integer tree_address) (integer
    keypair_index)
      (integer tree_index).
Proof.
  intros. unfold ShrincsProofs_Export_forsTreeRoot, fors_tree_root. cbv zeta.
  rewrite (same_climb _ _ (fun level => fors_tree_address (integer layer) (integer tree_address) (integer keypair_index)
    (Z.of_nat level + 1) (integer tree_index / 2 ^ (Z.of_nat level + 1)))).
  - rewrite same_tweakable_hash, same_value_at, same_drop. unfold ShrincsProofs_Spec_forsTreeAddress.
    rewrite same_address.
    into_rocq. apply fold_with. intros node level. unfold value_at. rewrite slice_after.
    replace (16 + level * 16) with ((level + 1) * 16) by lia.
    replace (16 + (level + 1) * 16) with ((level + 1 + 1) * 16) by lia.
    reflexivity.
  - intros level. unfold ShrincsProofs_Spec_forsTreeAddress. rewrite same_address. into_rocq.
    rewrite ancestor_is, next_level. reflexivity.
Qed.

Lemma same_fors_key : forall signature digest pk_seed layer tree_address keypair_index,
  numbers (ShrincsProofs_Export_forsPublicKey signature digest pk_seed layer tree_address keypair_index)
  = fors_public_key_from_signature (numbers signature) (numbers digest) (numbers pk_seed) (integer layer)
      (integer tree_address) (integer keypair_index).
Proof.
  intros. unfold ShrincsProofs_Export_forsPublicKey, fors_public_key_from_signature. cbv zeta.
  rewrite same_tweakable_hash. f_equal.
  - unfold ShrincsProofs_Spec_forsRootsAddress. rewrite same_address. into_rocq. reflexivity.
  - rewrite same_flatten. f_equal.
    rewrite (same_map_range _ _ numbers _ (fun tree =>
      fors_tree_root (slice (numbers signature) (tree * fors_tree_signature_size) ((tree + 1) *
        fors_tree_signature_size))
        (numbers pk_seed) (integer layer) (integer tree_address) (integer keypair_index)
        (Z.of_nat tree * 2 ^ Z.of_nat fors_tree_height
          + Z.of_nat (nth tree (base2b (numbers digest) fors_tree_height fors_trees) 0)))).
    + into_rocq. reflexivity.
    + intros tree _. rewrite same_fors_tree_root, same_slice. into_rocq. rewrite same_place_at, same_base2b. into_rocq.
      rewrite Nat2Z.inj_add, Nat2Z.inj_mul, Nat2Z.inj_pow. reflexivity.
Qed.

Lemma equal_numbers : forall left right, (left =? right) = (Z.of_nat left =? Z.of_nat right)%Z.
Proof.
  intros. destruct (Nat.eqb_spec left right), (Z.eqb_spec (Z.of_nat left) (Z.of_nat right)); lia || reflexivity.
Qed.

Theorem same_verify_stateless : forall message signature context pk_seed sl_root,
  truth (ShrincsProofs_Export_verifyStateless message signature context pk_seed sl_root)
  = slh_dsa_verify (numbers message) (numbers signature) (numbers context) (numbers pk_seed) (numbers sl_root).
Proof.
  intros. unfold ShrincsProofs_Export_verifyStateless, slh_dsa_verify. cbv zeta.
  rewrite both_is, same_beq, (same_length _ _ number). into_rocq.
  rewrite equal_numbers.
  match goal with |- context [(_ =? Z.of_nat ?whole)%Z] => replace (Z.of_nat whole) with 5776%Z by (vm_compute;
    reflexivity) end.
  destruct (Z.of_nat (length (numbers signature)) =? 5776)%Z; [| reflexivity]. cbn [andb negb].
  rewrite same_same_bytes, same_hypertree_root, same_fors_key, !same_slice, same_stateless_digest, !same_slice.
  into_rocq.
  rewrite !same_big_endian, size_is. into_rocq. rewrite <- !app_assoc.
  rewrite !Nat2Z.inj_mod, !Nat2Z.inj_pow, !same_from_bytes, !same_slice, same_stateless_digest, !same_slice. into_rocq.
  rewrite !same_big_endian, size_is. into_rocq. rewrite <- !app_assoc. unfold same_bytes. reflexivity.
Qed.

(* ---- The verification ---- *)

(* The two specifications give the same answer: the one the Rust is proved against, read from Lean, and the one the C is
   proved against. The elements of a signature are bytes. *)
Theorem the_two_specifications_agree : forall message signature context public_key,
  Forall (fun byte => byte < 256) signature ->
  truth (ShrincsProofs_Export_shrincsVerify (lean_numbers message) (lean_numbers signature) (lean_numbers context)
    (lean_numbers public_key))
  = shrincs_verify message signature context public_key.
Proof.
  intros message signature context public_key bytes.
  unfold ShrincsProofs_Export_shrincsVerify, shrincs_verify. cbv zeta.
  rewrite !both_is, same_ble, same_beq, !(same_length _ _ number), !numbers_of_lean_numbers. into_rocq. unfold size.
  destruct (Nat.leb_spec (length context) 255), (Z.ltb_spec 255 (Z.of_nat (length context))); try lia.
  destruct (Nat.eqb_spec (length public_key) 48), (Z.eqb_spec (Z.of_nat (length public_key)) 48); try lia;
    [| reflexivity].
  cbn [andb negb]. destruct signature as [| indicator others]; [reflexivity |].
  assert (first_low : indicator < 256) by (inversion bytes; assumption).
  cbn [lean_list].
  match goal with |- truth (?matcher ?motive (List_cons_inst1 _ ?head ?tail) ?none ?some) = _ =>
    let chosen := eval cbv beta in (some head tail) in
    change (matcher motive (List_cons_inst1 _ head tail) none some) with chosen end.
  rewrite (choice_is _ _ truth), same_beq, number_of_lean_number. into_rocq.
  rewrite equal_numbers. change (Z.of_nat 255) with fxmss_height.
  destruct (Z.eqb_spec (Z.of_nat indicator) fxmss_height) as [stateless | stateful].
  - rewrite same_verify_stateless. into_rocq. rewrite !same_slice, !numbers_of_lean_numbers. into_rocq. reflexivity.
  - change (List_cons_inst1 _ (lean_number indicator) (lean_numbers others)) with (lean_numbers (indicator :: others)).
    rewrite same_verify_stateful by (rewrite numbers_of_lean_numbers; cbn [nth]; unfold fxmss_height in stateful; lia).
    rewrite !same_slice, !numbers_of_lean_numbers. into_rocq. reflexivity.
Qed.
