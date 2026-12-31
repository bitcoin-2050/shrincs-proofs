(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The hash engine without the instructions of ARM (src/engine.h): lanes of blocks, two by two, and the
   whole blocks of one message. *)

Require Import VST.floyd.proofauto.
From ShrincsC Require Import library.
From ShrincsProofsC Require Import SpecificationSha256 ProgramSha256 ProgramStream.
Local Open Scope Z_scope.

#[export] Instance inhabitant_hash_words : Inhabitant hash_words := initial_hash.

(* ---- One group of lanes ---- *)

Lemma compress_group_length : forall hashes blocks, Zlength hashes = Zlength blocks ->
  Zlength (compress_group hashes blocks) = Zlength blocks.
Proof.
  intros. unfold compress_group. rewrite Zlength_map, !Zlength_correct in *. rewrite length_combine. lia.
Qed.

Lemma block_of_list : forall blocks lane, Forall whole_block blocks -> 0 <= lane < Zlength blocks ->
  Zlength (Znth lane blocks) = 64.
Proof. intros blocks lane whole inside. rewrite Forall_Znth in whole. apply whole, inside. Qed.

(* What becomes of the lane `lane`. *)
Definition lane_compressed (hashes : list hash_words) (blocks : list (list byte)) (lane : Z) : hash_words :=
  compress (Znth lane hashes) (block_words (byte_values (Znth lane blocks))).

Lemma Znth_compress_group : forall hashes blocks lane, Zlength hashes = Zlength blocks -> 0 <= lane < Zlength blocks ->
  Znth lane (compress_group hashes blocks) = lane_compressed hashes blocks lane.
Proof.
  intros hashes blocks lane same_length inside. unfold compress_group.
  rewrite Znth_map by (rewrite Zlength_correct, length_combine; rewrite !Zlength_correct in *; lia).
  unfold lane_compressed. rewrite !Zlength_correct in *.
  assert (pair_is : Znth lane (combine hashes blocks) = (Znth lane hashes, Znth lane blocks)).
  { unfold Znth. destruct (Z_lt_dec lane 0); [lia |]. rewrite <- combine_nth by lia. reflexivity. }
  rewrite pair_is. reflexivity.
Qed.

(* The hash values once the first `lane` blocks are compressed. *)
Definition lanes_done (hashes : list hash_words) (blocks : list (list byte)) (lane : Z) : list hash_words :=
  sublist 0 lane (compress_group hashes blocks) ++ sublist lane (Zlength hashes) hashes.

Lemma lanes_done_facts : forall hashes blocks lane, Zlength hashes = Zlength blocks -> 0 <= lane <= Zlength blocks ->
  Zlength (lanes_done hashes blocks lane) = Zlength blocks /\
  (forall position, lane <= position < Zlength blocks ->
     Znth position (lanes_done hashes blocks lane) = Znth position hashes) /\
  (lane < Zlength blocks ->
     lanes_done hashes blocks (lane + 1)
     = upd_Znth lane (lanes_done hashes blocks lane) (lane_compressed hashes blocks lane)).
Proof.
  intros hashes blocks lane same_length inside.
  pose proof (compress_group_length hashes blocks same_length) as group_length.
  split3; unfold lanes_done.
  - list_solve.
  - intros. list_solve.
  - intros another_lane. rewrite <- (Znth_compress_group hashes blocks lane) by lia. list_solve.
Qed.

Lemma no_lane_done : forall hashes blocks, lanes_done hashes blocks 0 = hashes.
Proof. intros. unfold lanes_done. rewrite sublist_nil. apply sublist_same; reflexivity. Qed.

Lemma every_lane_done : forall hashes blocks, Zlength hashes = Zlength blocks ->
  lanes_done hashes blocks (Zlength blocks) = compress_group hashes blocks.
Proof.
  intros hashes blocks same_length. unfold lanes_done.
  rewrite same_length, sublist_nil, app_nil_r. apply sublist_same; [reflexivity |].
  symmetry. apply compress_group_length, same_length.
Qed.

Lemma body_portable_lanes : semax_body Vprog Gprog f_shrincs_portable_lanes portable_lanes_spec.
Proof.
  start_function.
  forward.
  forward_loop (EX lane : Z,
    PROP (0 <= lane <= Zlength blocks)
    LOCAL (temp _lane (Vlong (Int64.repr lane)); temp _states states_pointer; temp _blocks blocks_pointer;
           temp _lane_count (Vlong (Int64.repr (Zlength blocks))); gvars gv)
    SEP (data_at states_share (tarray t_state (Zlength blocks)) (map stored_words (lanes_done hashes blocks lane))
           states_pointer;
         data_at blocks_share (tarray t_block (Zlength blocks)) (map (map Vubyte) blocks) blocks_pointer;
         constants_in_memory gv))%assert
    break: (EX lane : Z,
    PROP (0 <= lane <= Zlength blocks; Zlength blocks <= lane + 1)
    LOCAL (temp _lane (Vlong (Int64.repr lane)); temp _states states_pointer; temp _blocks blocks_pointer;
           temp _lane_count (Vlong (Int64.repr (Zlength blocks))); gvars gv)
    SEP (data_at states_share (tarray t_state (Zlength blocks)) (map stored_words (lanes_done hashes blocks lane))
           states_pointer;
         data_at blocks_share (tarray t_block (Zlength blocks)) (map (map Vubyte) blocks) blocks_pointer;
         constants_in_memory gv))%assert.
  - Exists 0. entailer!. rewrite no_lane_done. apply derives_refl.
  - Intros lane.
    forward_if.
    + (* Two more lanes. *)
      rewrite add64_repr, !Int64.unsigned_repr in H3 by rep_lia.
      destruct (lanes_done_facts hashes blocks lane H ltac:(lia)) as (done_length & not_done & one_more).
      destruct (lanes_done_facts hashes blocks (lane + 1) H ltac:(lia)) as (_ & _ & two_more).
      sep_apply (array_two_elements_aside states_share t_state (Zlength blocks) lane
        (map stored_words (lanes_done hashes blocks lane)) states_pointer (conj eq_refl I) ltac:(lia) ltac:(lia)
        ltac:(rewrite Zlength_map; exact done_length)).
      sep_apply (array_two_elements_aside blocks_share t_block (Zlength blocks) lane
        (map (map Vubyte) blocks) blocks_pointer (conj eq_refl I) ltac:(lia) ltac:(lia) ltac:(apply Zlength_map)).
      Intros.
      rewrite !(Znth_map _ stored_words), !(Znth_map _ (map Vubyte)), !not_done by lia.
      forward_call (offset_val (sizeof t_state * lane) states_pointer,
        offset_val (sizeof t_state * (lane + 1)) states_pointer,
        offset_val (sizeof t_block * lane) blocks_pointer, offset_val (sizeof t_block * (lane + 1)) blocks_pointer,
        states_share, states_share, blocks_share, blocks_share, Znth lane hashes, Znth (lane + 1) hashes,
        Znth lane blocks, Znth (lane + 1) blocks, gv).
      { entailer!. }
      { split; apply block_of_list; (assumption || lia). }
      fold (lane_compressed hashes blocks lane) (lane_compressed hashes blocks (lane + 1)).
      assert (states_now : upd_Znth (lane + 1) (upd_Znth lane (map stored_words (lanes_done hashes blocks lane))
          (stored_words (lane_compressed hashes blocks lane))) (stored_words (lane_compressed hashes blocks (lane + 1)))
        = map stored_words (lanes_done hashes blocks (lane + 2))).
      { replace (lane + 2) with (lane + 1 + 1) by lia. rewrite two_more, one_more by lia.
        rewrite <- !upd_Znth_map. reflexivity. }
      assert (blocks_now : upd_Znth (lane + 1) (upd_Znth lane (map (map Vubyte) blocks) (map Vubyte (Znth lane blocks)))
          (map Vubyte (Znth (lane + 1) blocks)) = map (map Vubyte) blocks).
      { rewrite !upd_Znth_map, two_elements_put_back by lia. reflexivity. }
      sep_apply (two_elements_given_back states_share t_state (Zlength blocks) lane
        (map stored_words (lanes_done hashes blocks lane)) _ states_pointer _ _ states_now).
      sep_apply (two_elements_given_back blocks_share t_block (Zlength blocks) lane (map (map Vubyte) blocks) _
        blocks_pointer _ _ blocks_now).
      forward.
      Exists (lane + 2).
      entailer!.
    + (* No pair of lanes is left. *)
      rewrite add64_repr, !Int64.unsigned_repr in H3 by rep_lia.
      forward. Exists lane. entailer!.
  - Intros lane.
    forward_if.
    + (* The last lane alone. *)
      destruct (lanes_done_facts hashes blocks lane H ltac:(lia)) as (done_length & not_done & one_more).
      sep_apply (array_element_aside states_share t_state (Zlength blocks) lane
        (map stored_words (lanes_done hashes blocks lane)) states_pointer (conj eq_refl I) ltac:(lia)
        ltac:(rewrite Zlength_map; exact done_length)).
      sep_apply (array_element_aside blocks_share t_block (Zlength blocks) lane
        (map (map Vubyte) blocks) blocks_pointer (conj eq_refl I) ltac:(lia) ltac:(apply Zlength_map)).
      Intros.
      rewrite (Znth_map _ stored_words), (Znth_map _ (map Vubyte)), not_done by lia.
      forward_call (offset_val (sizeof t_state * lane) states_pointer,
        offset_val (sizeof t_block * lane) blocks_pointer,
        states_share, blocks_share, Znth lane hashes, Znth lane blocks, gv).
      { entailer!. }
      { apply block_of_list; (assumption || lia). }
      fold (lane_compressed hashes blocks lane).
      assert (states_now : upd_Znth lane (map stored_words (lanes_done hashes blocks lane))
          (stored_words (lane_compressed hashes blocks lane)) = map stored_words (compress_group hashes blocks)).
      { rewrite upd_Znth_map, <- one_more by lia. replace (lane + 1) with (Zlength blocks) by lia.
        rewrite every_lane_done by assumption. reflexivity. }
      assert (blocks_now : upd_Znth lane (map (map Vubyte) blocks) (map Vubyte (Znth lane blocks))
        = map (map Vubyte) blocks) by (rewrite upd_Znth_map, element_put_back by lia; reflexivity).
      sep_apply (element_given_back states_share t_state (Zlength blocks) lane
        (map stored_words (lanes_done hashes blocks lane)) _ states_pointer _ states_now).
      sep_apply (element_given_back blocks_share t_block (Zlength blocks) lane (map (map Vubyte) blocks) _
        blocks_pointer _ blocks_now).
      entailer!.
    + forward. replace lane with (Zlength blocks) by lia. rewrite every_lane_done by assumption. entailer!.
Qed.

(* ---- Groups, one after the other ---- *)

Definition group_of (lanes : Z) (group : list (list byte)) : Prop := Zlength group = lanes /\ Forall whole_block group.

Lemma concat_length : forall (blocks : list (list byte)), Forall whole_block blocks ->
  Zlength (concat blocks) = 64 * Zlength blocks.
Proof.
  intros blocks whole. induction whole as [| block others block_length _ induction_hypothesis]; [reflexivity |].
  cbn [concat]. rewrite Zlength_app, Zlength_cons, induction_hypothesis, block_length. lia.
Qed.

Lemma groups_length : forall lanes groups, Forall (group_of lanes) groups ->
  Zlength (concat groups) = lanes * Zlength groups /\ Forall whole_block (concat groups).
Proof.
  intros lanes groups uniform.
  induction uniform as [| group others [group_length whole] _ [others_length others_whole]].
  - split; [rewrite Zlength_nil; simpl; rewrite Zlength_nil; lia | constructor].
  - cbn [concat]. rewrite Zlength_app, Zlength_cons, others_length, group_length.
    split; [lia | apply Forall_app; split; assumption].
Qed.

(* Before the group `group`, it, and after it. *)
Lemma groups_cut : forall lanes (groups : list (list (list byte))) group,
  Forall (group_of lanes) groups -> 0 <= group < Zlength groups ->
  let before := concat (concat (sublist 0 group groups)) in
  concat (concat groups)
    = before ++ concat (Znth group groups) ++ concat (concat (sublist (group + 1) (Zlength groups) groups)) /\
  Zlength before = 64 * (group * lanes) /\ group_of lanes (Znth group groups).
Proof.
  intros lanes groups group uniform inside before.
  assert (cut : groups = sublist 0 group groups ++ [Znth group groups] ++ sublist (group + 1) (Zlength groups) groups)
    by list_solve.
  split3.
  - subst before. rewrite cut at 1. rewrite !concat_app. cbn [concat app]. rewrite app_nil_r. reflexivity.
  - assert (uniform_before : Forall (group_of lanes) (sublist 0 group groups)) by (apply Forall_sublist; exact uniform).
    destruct (groups_length lanes _ uniform_before) as [before_length before_whole].
    subst before. rewrite concat_length, before_length, Zlength_sublist by (assumption || lia). lia.
  - rewrite Forall_Znth in uniform. apply uniform, inside.
Qed.

Lemma compress_groups_length : forall groups hashes, Forall (group_of (Zlength hashes)) groups ->
  Zlength (fold_left compress_group groups hashes) = Zlength hashes.
Proof.
  induction groups as [| group others induction_hypothesis]; intros hashes uniform; [reflexivity |].
  inversion uniform as [| ? ? [group_length _] others_uniform]; subst.
  cbn [fold_left].
  assert (same_length : Zlength (compress_group hashes group) = Zlength hashes)
    by (rewrite compress_group_length; congruence).
  rewrite induction_hypothesis; rewrite same_length; [reflexivity | exact others_uniform].
Qed.

Lemma body_compress_lane_sequences_of :
  semax_body Vprog Gprog f_shrincs_compress_lane_sequences_of compress_lane_sequences_of_spec.
Proof.
  start_function.
  change (Forall (group_of (Zlength hashes)) groups) in H0. rename H into lanes_range, H0 into uniform.
  destruct (groups_length _ _ uniform) as [all_length all_whole].
  assert (bytes_length : Zlength (concat (concat groups)) = 64 * (Zlength hashes * Zlength groups))
    by (rewrite concat_length, all_length by assumption; reflexivity).
  assert_PROP (Zlength (concat (concat groups)) <= Int64.max_unsigned) as enough_addresses
    by (sep_apply (bytes_at_bound blocks_share (concat (concat groups)) blocks_pointer); entailer!).
  pose proof (Zlength_nonneg groups) as groups_nonnegative.
  assert (fewer_groups : Zlength groups <= Zlength hashes * Zlength groups) by nia.
  assert (groups_few : 64 * Zlength groups <= Int64.max_unsigned)
    by (rewrite bytes_length in enough_addresses; lia).
  unfold engine_at. Intros engine compressions.
  forward. forward. simpl.
  forward_for_simple_bound (Zlength groups) (EX group : Z,
    PROP ()
    LOCAL (gvars gv; temp _states states_pointer; temp _blocks blocks_pointer;
           temp _lane_count (Vlong (Int64.repr (Zlength hashes))); temp _group_count (Vlong (Int64.repr (Zlength groups))))
    SEP (engine_at engine_share engine_pointer;
         data_at states_share (tarray t_state (Zlength hashes))
           (map stored_words (fold_left compress_group (sublist 0 group groups) hashes)) states_pointer;
         bytes_at blocks_share (concat (concat groups)) blocks_pointer; constants_in_memory gv))%assert.
  - unfold engine_at. entailer!.
    Exists engine (Int64.add compressions (Int64.repr (Zlength hashes * Zlength groups))). apply derives_refl.
  - rename i into group, H into group_inside.
    destruct (groups_cut _ groups group uniform ltac:(lia)) as (cut & before_length & here_length & here_whole).
    set (before := concat (concat (sublist 0 group groups))) in *.
    set (here := Znth group groups) in *.
    set (after := concat (concat (sublist (group + 1) (Zlength groups) groups))) in *.
    rewrite cut, !bytes_at_app, before_length.
    rewrite <- (blocks_are_their_bytes blocks_share here) by exact here_whole.
    Intros.
    pose proof (compress_groups_length (sublist 0 group groups) hashes
      ltac:(apply Forall_sublist; exact uniform)) as states_length.
    forward_call (states_pointer, offset_val (64 * (group * Zlength hashes)) blocks_pointer, states_share, blocks_share,
      fold_left compress_group (sublist 0 group groups) hashes, here, gv).
    { rewrite here_length. entailer!. }
    { rewrite here_length. cancel. }
    rewrite (blocks_are_their_bytes blocks_share here) by exact here_whole.
    rewrite here_length.
    assert (one_more_group : sublist 0 (group + 1) groups = sublist 0 group groups ++ [here])
      by (subst here; list_solve).
    rewrite one_more_group, fold_left_app, cut, !bytes_at_app, before_length. cbn [fold_left].
    entailer!.
  - rewrite sublist_same by lia. entailer!.
Qed.

(* ---- The whole blocks of one message ---- *)

Lemma pieces_map : forall (first second : Type) (change : first -> second) size count (elements : list first),
  pieces size (map change elements) count = map (map change) (pieces size elements count).
Proof.
  induction count as [| count induction_hypothesis]; intros elements; [reflexivity |].
  cbn [pieces map]. rewrite skipn_map, induction_hypothesis, firstn_map. reflexivity.
Qed.

Lemma pieces_are_blocks : forall count (blocks : list byte), Zlength blocks = 64 * Z.of_nat count ->
  let groups := map (fun block => [block]) (pieces 64 blocks count) in
  concat (concat groups) = blocks /\ Forall (group_of 1) groups /\ Zlength groups = Z.of_nat count.
Proof.
  induction count as [| count induction_hypothesis]; intros blocks blocks_length.
  - split3; [| constructor | reflexivity]. symmetry. apply Zlength_nil_inv. lia.
  - assert (first_length : Zlength (firstn 64 blocks) = 64) 
      by (rewrite Zlength_correct in *; rewrite length_firstn; lia).
    destruct (induction_hypothesis (skipn 64 blocks)) as (same_bytes & uniform & groups_count).
    { rewrite Zlength_correct in *. rewrite length_skipn. lia. }
    cbv zeta in *. cbn [pieces map]. split3.
    + cbn [concat app]. rewrite same_bytes. apply firstn_skipn.
    + constructor; [split; [reflexivity | constructor; [exact first_length | constructor]] | exact uniform].
    + rewrite Zlength_cons, groups_count. lia.
Qed.

Lemma one_lane_is_one_message : forall (blocks : list (list byte)) hash,
  fold_left compress_group (map (fun block => [block]) blocks) [hash]
  = [fold_left (fun hash block => compress hash (block_words block)) (map byte_values blocks) hash].
Proof. induction blocks as [| block others induction_hypothesis]; intros hash; [reflexivity | apply induction_hypothesis]. Qed.

Lemma one_state_is_an_array : forall state_share (words : list val) pointer,
  data_at state_share t_state words pointer = data_at state_share (tarray t_state 1) [words] pointer.
Proof. intros. symmetry. apply data_at_singleton_array_eq. reflexivity. Qed.

Lemma body_compress_blocks_of : semax_body Vprog Gprog f_shrincs_compress_blocks_of compress_blocks_of_spec.
Proof.
  start_function.
  destruct (pieces_are_blocks (Z.to_nat count) blocks ltac:(lia)) as (same_bytes & uniform & groups_count).
  cbv zeta in same_bytes, uniform, groups_count.
  set (groups := map (fun block => [block]) (pieces 64 blocks (Z.to_nat count))) in *.
  rewrite Z2Nat.id in groups_count by lia.
  rewrite one_state_is_an_array.
  forward_call (engine_pointer, state_pointer, blocks_pointer, engine_share, state_share, blocks_share, [hash], groups,
    secrecy, gv).
  { rewrite groups_count. entailer!. }
  { rewrite same_bytes. cancel. }
  { change (Zlength [hash]) with 1. lia. }
  assert (result_is : fold_left compress_group groups [hash] = [hash_blocks hash (byte_values blocks)]).
  { subst groups. rewrite one_lane_is_one_message. unfold hash_blocks.
    assert (blocks_count : (length (byte_values blocks) / 64 = Z.to_nat count)%nat).
    { unfold byte_values. rewrite length_map. rewrite Zlength_correct in H0.
      replace (length blocks) with (Z.to_nat count * 64)%nat by lia. apply Nat.div_mul. lia. }
    rewrite blocks_count. unfold byte_values at 2. rewrite pieces_map. reflexivity. }
  rewrite result_is, same_bytes.
  change (Zlength [hash]) with 1. cbn [map].
  rewrite <- one_state_is_an_array.
  entailer!.
Qed.
(*HERE*)
