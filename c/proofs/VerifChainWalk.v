(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The chains of the C library (src/chains.h), once sorted: one step of those that still walk, then the whole walk. *)

Require Import VST.floyd.proofauto.
From ShrincsC Require Import library.
From ShrincsProofsC Require Import SpecificationSha256 SpecificationHashes ProgramSha256 ProgramStandardLibrary
  ProgramStream ProgramTweakable ChainOrder ProgramChains HashFacts BigEndian Cells VerifStream VerifDigest VerifAddresses
  VerifBlocks VerifTweakable VerifChains.
Local Open Scope Z_scope.

(* ---- One step of the chains that walk ---- *)

(* The hash of the block of a chain is the value it reaches with one more step. *)
Lemma hash_of_a_block : forall pk_seed walk values chain count, Zlength pk_seed = 16 -> good_walk walk ->
  good_values walk values -> 0 <= chain < chain_count walk -> 0 <= count ->
  block_hash (seeded_state pk_seed) (block_of pk_seed walk values chain count)
  = value_after pk_seed walk values (count + 1) chain.
Proof.
  intros pk_seed walk values chain count seed_length good values_good inside nonnegative.
  destruct good as (_ & _ & key_length & _). destruct values_good as [value_count value_lengths].
  rewrite Forall_Znth in value_lengths.
  unfold block_of. rewrite tweakable_hash_of_a_block.
  - unfold value_after. replace (Z.to_nat (count + 1)) with (S (Z.to_nat count)) by lia. cbn [walked].
    rewrite Z2Nat.id by lia. reflexivity.
  - exact seed_length.
  - apply step_address_length, key_length.
  - unfold value_after. rewrite walked_length by (apply value_lengths; lia). lia.
Qed.

Lemma order_size : forall walk, good_walk walk -> Zlength (order_of walk) = chain_count walk.
Proof.
  intros walk good. pose proof good as (_ & _ & _ & _ & some_chains & _).
  exact (walking_order_length (chain_count walk) (steps_of walk) ltac:(lia)
    (fun chain inside => proj1 (steps_few walk good chain inside))).
Qed.

Lemma order_walks : forall walk step slot, good_walk walk -> 0 <= step <= 15 -> 0 <= slot < chain_count walk ->
  slot < walking_count (steps_of walk) (chain_count walk) step <-> step < steps_of walk (Znth slot (order_of walk)).
Proof.
  intros walk step slot good small inside. pose proof good as (_ & _ & _ & _ & some_chains & _).
  apply (walks_iff (chain_count walk) (steps_of walk)
    (fun chain chain_inside => proj1 (steps_few walk good chain chain_inside)) step slot small).
  change (0 <= slot < Zlength (order_of walk)). rewrite order_size by exact good. exact inside.
Qed.

Lemma order_holds_every_chain : forall walk chain, good_walk walk ->
  In chain (order_of walk) <-> 0 <= chain < chain_count walk.
Proof.
  intros walk chain good.
  exact (in_walking_order (chain_count walk) (steps_of walk)
    (fun chain inside => proj1 (steps_few walk good chain inside)) chain).
Qed.

(* The proofs below speak of the order through these facts: nothing has to compute it. *)
Opaque order_of.

(* A list read place after place. *)
Lemma map_by_places : forall (element result : Type) (default : Inhabitant element) (function : element -> result)
    (elements : list element),
  map function elements = map (fun place => function (Znth place elements)) (upto (Zlength elements)).
Proof.
  intros element result default function elements. pose proof (Zlength_nonneg elements).
  rewrite <- (map_map (fun place => Znth place elements) function). f_equal.
  induction elements as [| last others induction_hypothesis] using rev_ind; [reflexivity |].
  pose proof (Zlength_nonneg others). rewrite Zlength_app, Zlength_cons, Zlength_nil in *.
  replace (Zlength others + Z.succ 0) with (Zlength others + 1) by lia. rewrite upto_next, map_app by lia. cbn [map].
  rewrite Znth_app2, Z.sub_diag, Znth_0_cons by lia. f_equal.
  rewrite induction_hypothesis at 1 by lia. apply map_ext_in. intros place inside. apply in_upto in inside.
  rewrite Znth_app1 by lia. reflexivity.
Qed.

(* The blocks while a step is made: the chains at the first `done` places have made it. *)
Definition block_while (pk_seed : list byte) (walk : key_walk) (values : list (list byte)) (step done slot : Z)
    : list byte :=
  let chain := Znth slot (order_of walk) in
  block_of pk_seed walk values chain (made_after walk (if slot <? done then step + 1 else step) chain).
Definition blocks_while (pk_seed : list byte) (walk : key_walk) (values : list (list byte)) (step done : Z)
    : list (list byte) :=
  map (block_while pk_seed walk values step done) (upto (chain_count walk)).

Lemma blocks_while_length : forall pk_seed walk values step done, good_walk walk ->
  Zlength (blocks_while pk_seed walk values step done) = chain_count walk.
Proof.
  intros pk_seed walk values step done good. destruct good as (_ & _ & _ & _ & some_chains & _).
  unfold blocks_while. rewrite Zlength_map. apply upto_length. lia.
Qed.

Lemma Znth_blocks_while : forall (default : Inhabitant (list byte)) pk_seed walk values step done slot,
  good_walk walk -> 0 <= slot < chain_count walk ->
  Znth slot (blocks_while pk_seed walk values step done) = block_while pk_seed walk values step done slot.
Proof.
  intros default pk_seed walk values step done slot good inside. unfold blocks_while.
  rewrite Znth_map by (rewrite upto_length; lia). rewrite Znth_upto by lia. reflexivity.
Qed.

Lemma blocks_while_none : forall pk_seed walk values step, good_walk walk ->
  map (fun chain => block_of pk_seed walk values chain (made_after walk step chain)) (order_of walk)
  = blocks_while pk_seed walk values step 0.
Proof.
  intros pk_seed walk values step good. rewrite (map_by_places Z _ _ _ (order_of walk)), order_size by exact good.
  unfold blocks_while. apply map_ext_in. intros slot inside. apply in_upto in inside. unfold block_while.
  destruct (Z.ltb_spec slot 0); [lia | reflexivity].
Qed.

Lemma blocks_while_next : forall pk_seed walk values step done, good_walk walk -> 0 <= done < chain_count walk ->
  upd_Znth done (blocks_while pk_seed walk values step done)
    (block_of pk_seed walk values (Znth done (order_of walk)) (made_after walk (step + 1) (Znth done (order_of walk))))
  = blocks_while pk_seed walk values step (done + 1).
Proof.
  intros pk_seed walk values step done good inside.
  pose proof (blocks_while_length pk_seed walk values step done good) as length_before.
  pose proof (blocks_while_length pk_seed walk values step (done + 1) good) as length_after.
  apply Znth_eq_ext; rewrite upd_Znth_Zlength by lia; [lia |]. intros slot slot_inside.
  rewrite Znth_blocks_while by (assumption || lia). unfold block_while.
  destruct (Z.eq_dec slot done) as [same | other].
  - subst slot. rewrite upd_Znth_same by lia. destruct (Z.ltb_spec done (done + 1)); [reflexivity | lia].
  - rewrite upd_Znth_diff by lia. rewrite Znth_blocks_while by (assumption || lia). unfold block_while.
    destruct (Z.ltb_spec slot done), (Z.ltb_spec slot (done + 1)); reflexivity || lia.
Qed.

(* Once the chains that walk have made the step, all have: the others had no step left. *)
Lemma blocks_while_all : forall pk_seed walk values step, good_walk walk -> 0 <= step < 15 ->
  blocks_while pk_seed walk values step (walking_count (steps_of walk) (chain_count walk) step)
  = map (fun chain => block_of pk_seed walk values chain (made_after walk (step + 1) chain)) (order_of walk).
Proof.
  intros pk_seed walk values step good step_range.
  rewrite (map_by_places Z _ _ _ (order_of walk)), order_size by exact good.
  unfold blocks_while. apply map_ext_in. intros slot inside. apply in_upto in inside. unfold block_while.
  pose proof (order_walks walk step slot good ltac:(lia) inside) as walks.
  destruct (Z.ltb_spec slot (walking_count (steps_of walk) (chain_count walk) step)); [reflexivity |].
  f_equal. unfold made_after. lia.
Qed.
Lemma body_sorted_step : semax_body Vprog Gprog f_shrincs_sorted_step sorted_step_spec.
Proof.
  start_function. rename H into good, H0 into values_good, H1 into step_range.
  pose proof good as (struct_readable & bytes_readable & key_length & steps_length & some_chains & in_one_key & within).
  assert (few : forall chain, 0 <= chain < chain_count walk -> 0 <= steps_of walk chain <= 15)
    by (intros chain inside; apply (steps_few walk good chain inside)).
  set (order := order_of walk) in *. set (walking := walking_count (steps_of walk) (chain_count walk) step) in *.
  pose proof (order_size walk good) as order_length. fold order in order_length.
  pose proof (walking_count_bound (steps_of walk) (chain_count walk) step ltac:(lia)) as walking_bound.
  fold walking in walking_bound.
  unfold sorted_at at 1. Intros. rename H into fits, H1 into order_inside. clear H0.
  assert_PROP (Zlength pk_seed = 16) as seed_length
    by (sep_apply (hashes_somewhere hashes_share pk_seed hashes); entailer!).
  (* No more chains walk than were sorted. *)
  forward.
  forward_if (temp _walking_count (Vlong (Int64.repr walking))).
  { exfalso. lia. }
  { forward. entailer!. }
  forward.
  (* The blocks of the chains that walk, and those of the others. *)
  set (block_at := fun chain => block_of pk_seed walk values chain (made_after walk step chain)).
  assert (blocks_split : map block_at order = map block_at (sublist 0 walking order)
      ++ map block_at (sublist walking (chain_count walk) order)).
  { rewrite <- map_app, <- sublist_split, sublist_same by lia. reflexivity. }
  pose proof (sorted_blocks pk_seed walk values order (made_after walk step) good values_good order_inside) as blocks_whole.
  fold block_at in blocks_whole.
  assert (walkers_whole : Forall (fun block => Zlength block = 64) (map block_at (sublist 0 walking order))).
  { rewrite blocks_split in blocks_whole. apply Forall_app in blocks_whole. exact (proj1 blocks_whole). }
  assert (walkers_count : Zlength (map block_at (sublist 0 walking order)) = walking)
    by (rewrite Zlength_map, Zlength_sublist by lia; lia).
  rewrite blocks_split, concat_app, bytes_at_app.
  rewrite (concat_of_same_size _ 64 walkers_whole), walkers_count. Intros.
  rewrite (empty_cells_cut sorted_share (16 * walking) 2240 (outputs_of sorted)) by lia. Intros.
  forward_call (hashes, blocks_of sorted, outputs_of sorted, hashes_share, sorted_share, sorted_share, pk_seed,
    map block_at (sublist 0 walking order), gv).
  { entailer!. rewrite walkers_count. unfold blocks_of, outputs_of.
    rewrite !field_address_offset by auto with field_compatible. simpl. auto. }
  { rewrite walkers_count. cancel. }
  (* Each output is the value its chain reaches with this step. *)
  assert (outputs_are : map (block_hash (seeded_state pk_seed)) (map block_at (sublist 0 walking order))
      = map (value_after pk_seed walk values (step + 1)) (sublist 0 walking order)).
  { rewrite map_map. apply map_ext_in. intros chain member. apply In_Znth in member.
    destruct member as (slot & slot_inside & is_chain). rewrite Zlength_sublist in slot_inside by lia.
    rewrite Znth_sublist, Z.add_0_r in is_chain by lia.
    pose proof (order_walks walk step slot good ltac:(lia) ltac:(lia)) as walks. fold order walking in walks.
    rewrite is_chain in walks. pose proof (proj1 walks ltac:(lia)) as more.
    unfold block_at. replace (made_after walk step chain) with step by (unfold made_after; lia).
    apply hash_of_a_block; try assumption; try lia.
    rewrite Forall_Znth in order_inside. rewrite <- is_chain. apply order_inside. lia. }
  rewrite outputs_are. clear outputs_are.
  assert (blocks_back : bytes_at sorted_share (concat (map block_at (sublist 0 walking order))) (blocks_of sorted)
      * bytes_at sorted_share (concat (map block_at (sublist walking (chain_count walk) order)))
          (offset_val (64 * walking) (blocks_of sorted))
      |-- bytes_at sorted_share (concat (blocks_while pk_seed walk values step 0)) (blocks_of sorted)).
  { rewrite <- blocks_while_none by exact good. fold order. change (fun chain => block_of pk_seed walk values chain
      (made_after walk step chain)) with block_at.
    rewrite blocks_split, concat_app, bytes_at_app, (concat_of_same_size _ 64 walkers_whole), walkers_count.
    apply derives_refl. }
  sep_apply blocks_back. clear blocks_back.
  set (reached := map (value_after pk_seed walk values (step + 1)) (sublist 0 walking order)).
  assert (reached_count : Zlength reached = walking)
    by (unfold reached; rewrite Zlength_map, Zlength_sublist by lia; lia).
  pose proof values_good as [value_count value_lengths]. rewrite Forall_Znth in value_lengths.
  assert (reached_whole : Forall (fun value => Zlength value = 16) reached).
  { unfold reached. apply Forall_map. apply Forall_sublist. eapply Forall_impl; [| exact order_inside].
    intros chain inside. cbv beta in inside. unfold value_after. apply walked_length, value_lengths. lia. }
  forward_for_simple_bound walking (EX done : Z,
    PROP ()
    LOCAL (temp _walking_count (Vlong (Int64.repr walking)); gvars gv; temp _sorted sorted; temp _hashes hashes;
           temp _relative_step (Vint (Int.repr step)))
    SEP (hashes_at hashes_share pk_seed hashes;
         bytes_at sorted_share (concat (blocks_while pk_seed walk values step done)) (blocks_of sorted);
         bytes_at sorted_share (concat reached) (outputs_of sorted); constants_in_memory gv;
         data_at_ sorted_share (tarray tuchar (8960 - 64 * Zlength order))
           (offset_val (64 * Zlength order) (blocks_of sorted));
         field_at sorted_share t_sorted_chains (DOT _start_indexes)
           (filled (map (fun chain => Znth chain (walk_starts walk)) order)) sorted;
         field_at sorted_share t_sorted_chains (DOT _positions) (filled (map Byte.repr order)) sorted;
         data_at_ sorted_share (tarray tuchar (2240 - 16 * walking)) (offset_val (16 * walking) (outputs_of sorted));
         field_at sorted_share t_sorted_chains (DOT _count) (Vlong (Int64.repr (Zlength order))) sorted;
         field_at sorted_share t_sorted_chains (DOT _secrecy) (Vint (Int.repr 0)) sorted;
         spacer sorted_share 11492 11496 sorted))%assert.
  { entailer!. }
  { rename i into done, H into done_inside.
    set (chain := Znth done order).
    assert (chain_inside : 0 <= chain < chain_count walk)
      by (rewrite Forall_Znth in order_inside; apply order_inside; lia).
    assert (start_there : forall default : Inhabitant val,
        @Znth _ default done (filled (map (fun chain => Znth chain (walk_starts walk)) order))
        = Vubyte (Znth chain (walk_starts walk))).
    { intros default. unfold filled. rewrite Znth_app1 by (rewrite !Zlength_map; lia).
      rewrite !Znth_map by (rewrite ?Zlength_map; lia). reflexivity. }
    forward.
    { entailer!. rewrite (start_there _). simpl. rewrite Int.unsigned_repr by rep_lia. rep_lia. }
    rewrite (start_there _). forward.
    rewrite !add_repr. change (Byte.unsigned (Znth chain (walk_starts walk))) with (start_of walk chain).
    (* This chain walks: its block and its output, apart from the others. *)
    pose proof (order_walks walk step done good ltac:(lia) ltac:(lia)) as walks. fold order walking chain in walks.
    pose proof (proj1 walks ltac:(lia)) as more. clear walks.
    pose proof (within chain chain_inside) as short.
    assert (start_low : 0 <= start_of walk chain) by (unfold start_of; rep_lia).
    assert (block_there : Znth done (blocks_while pk_seed walk values step done)
        = padded_tail (step_address (walk_key walk) chain (start_of walk chain + step)
            ++ value_after pk_seed walk values step chain)).
    { rewrite Znth_blocks_while by (assumption || lia). unfold block_while. fold order chain.
      destruct (Z.ltb_spec done done); [lia |]. replace (made_after walk step chain) with step by (unfold made_after; lia).
      reflexivity. }
    assert (output_there : Znth done reached = value_after pk_seed walk values (step + 1) chain).
    { unfold reached. rewrite Znth_map by (rewrite Zlength_sublist by lia; lia).
      rewrite Znth_sublist, Z.add_0_r by lia. reflexivity. }
    assert (next_block : padded_tail ((sublist 0 18 (step_address (walk_key walk) chain (start_of walk chain + step))
          ++ bytes_of (big_endian 4 (start_of walk chain + step + 1))) ++ value_after pk_seed walk values (step + 1) chain)
        = block_of pk_seed walk values chain (made_after walk (step + 1) chain)).
    { replace (made_after walk (step + 1) chain) with (step + 1) by (unfold made_after; lia).
      unfold block_of. f_equal. f_equal. unfold step_address. rewrite app_assoc, sublist_app1, sublist_same
        by (rewrite ?Zlength_app, ?Zlength_sublist, ?big_endian_length by lia; lia).
      rewrite <- app_assoc. replace (start_of walk chain + (step + 1)) with (start_of walk chain + step + 1) by lia.
      reflexivity. }
    pose proof (blocks_while_length pk_seed walk values step done good) as pieces_count.
    assert (pieces_whole : Forall (fun piece => Zlength piece = 64) (blocks_while pk_seed walk values step done)).
    { apply Forall_Znth. intros slot slot_inside. rewrite Znth_blocks_while by (assumption || lia).
      apply block_of_length; try assumption. rewrite Forall_Znth in order_inside. apply order_inside. lia. }
    sep_apply (piece_of_pieces_aside sorted_share (blocks_while pk_seed walk values step done) 64 done
      (block_of pk_seed walk values chain (made_after walk (step + 1) chain)) (blocks_of sorted) pieces_whole ltac:(lia)
      (block_of_length pk_seed walk values chain _ good values_good chain_inside)).
    sep_apply (piece_of_pieces_aside sorted_share reached 16 done (Znth done reached) (outputs_of sorted) reached_whole
      ltac:(lia) ltac:(rewrite Forall_Znth in reached_whole; apply reached_whole; lia)).
    rewrite element_put_back by lia.
    Intros. rewrite block_there, output_there.
    unfold chain at 2. rewrite blocks_while_next by (assumption || (fold order; lia)). fold order chain.
    forward_call (offset_val (64 * done) (blocks_of sorted), offset_val (16 * done) (outputs_of sorted), sorted_share,
      sorted_share, step_address (walk_key walk) chain (start_of walk chain + step), value_after pk_seed walk values step chain,
      value_after pk_seed walk values (step + 1) chain, Int.repr (start_of walk chain + step + 1)).
    { entailer!. unfold blocks_of, outputs_of. rewrite !field_address_offset by auto with field_compatible.
      simpl. rewrite ?offset_offset_val, Z.add_0_l, Z.add_0_r. reflexivity. }
    { split3.
      - apply step_address_length, key_length.
      - unfold value_after. apply walked_length, value_lengths. lia.
      - unfold value_after. apply walked_length, value_lengths. lia. }
    rewrite Int.unsigned_repr by rep_lia. rewrite next_block.
    sep_apply (modus_ponens_wand (bytes_at sorted_share
      (block_of pk_seed walk values chain (made_after walk (step + 1) chain)) (offset_val (64 * done) (blocks_of sorted)))).
    sep_apply (modus_ponens_wand (bytes_at sorted_share (value_after pk_seed walk values (step + 1) chain)
      (offset_val (16 * done) (outputs_of sorted)))).
    entailer!. }
  unfold walking at 1. rewrite blocks_while_all by (assumption || lia). fold order.
  sep_apply (bytes_to_overwrite sorted_share (concat reached) (16 * walking) (outputs_of sorted)
    ltac:(rewrite (concat_of_same_size _ 16 reached_whole); lia)).
  sep_apply (cells_joined sorted_share (16 * walking) 2240 (outputs_of sorted) ltac:(lia)).
  unfold sorted_at. entailer!.
Qed.

(* ---- The whole walk ---- *)

(* The values while they are given back: the chains at the first `done` places have theirs. *)
Definition value_while (pk_seed : list byte) (walk : key_walk) (values : list (list byte)) (done chain : Z) : list byte :=
  if in_dec Z.eq_dec chain (sublist 0 done (order_of walk)) then
    value_after pk_seed walk values (steps_of walk chain) chain
  else Znth chain values.
Definition values_while (pk_seed : list byte) (walk : key_walk) (values : list (list byte)) (done : Z)
    : list (list byte) :=
  map (value_while pk_seed walk values done) (upto (chain_count walk)).

Lemma values_while_length : forall pk_seed walk values done, good_walk walk ->
  Zlength (values_while pk_seed walk values done) = chain_count walk.
Proof.
  intros pk_seed walk values done good. destruct good as (_ & _ & _ & _ & some_chains & _).
  unfold values_while. rewrite Zlength_map. apply upto_length. lia.
Qed.

Lemma Znth_values_while : forall (default : Inhabitant (list byte)) pk_seed walk values done chain,
  good_walk walk -> 0 <= chain < chain_count walk ->
  Znth chain (values_while pk_seed walk values done) = value_while pk_seed walk values done chain.
Proof.
  intros default pk_seed walk values done chain good inside. unfold values_while.
  rewrite Znth_map by (rewrite upto_length; lia). rewrite Znth_upto by lia. reflexivity.
Qed.

Lemma value_while_length : forall pk_seed walk values done chain, good_values walk values ->
  0 <= chain < chain_count walk -> Zlength (value_while pk_seed walk values done chain) = 16.
Proof.
  intros pk_seed walk values done chain values_good inside. destruct values_good as [value_count value_lengths].
  rewrite Forall_Znth in value_lengths. unfold value_while.
  destruct (in_dec Z.eq_dec chain (sublist 0 done (order_of walk))); [| apply value_lengths; lia].
  unfold value_after. apply walked_length, value_lengths. lia.
Qed.

Lemma values_while_none : forall pk_seed walk values, good_walk walk -> good_values walk values ->
  values = values_while pk_seed walk values 0.
Proof.
  intros pk_seed walk values good values_good. destruct values_good as [value_count _].
  pose proof (values_while_length pk_seed walk values 0 good) as same_length.
  apply Znth_eq_ext; [lia |]. intros chain inside. rewrite Znth_values_while by (assumption || lia).
  unfold value_while. rewrite sublist_nil. destruct (in_dec Z.eq_dec chain []); [contradiction | reflexivity].
Qed.

Lemma values_while_next : forall pk_seed walk values done, good_walk walk -> 0 <= done < chain_count walk ->
  upd_Znth (Znth done (order_of walk)) (values_while pk_seed walk values done)
    (value_after pk_seed walk values (steps_of walk (Znth done (order_of walk))) (Znth done (order_of walk)))
  = values_while pk_seed walk values (done + 1).
Proof.
  intros pk_seed walk values done good inside. pose proof (order_size walk good) as order_length.
  set (given := Znth done (order_of walk)).
  assert (given_inside : 0 <= given < chain_count walk)
    by (apply (order_holds_every_chain walk given good), Znth_In; lia).
  pose proof (values_while_length pk_seed walk values done good) as length_before.
  pose proof (values_while_length pk_seed walk values (done + 1) good) as length_after.
  apply Znth_eq_ext; rewrite upd_Znth_Zlength by lia; [lia |]. intros chain chain_inside.
  rewrite Znth_values_while by (assumption || lia). unfold value_while.
  rewrite (sublist_split 0 done (done + 1)), (sublist_len_1 done) by lia. fold given.
  destruct (Z.eq_dec chain given) as [same | other].
  - subst chain. rewrite upd_Znth_same by lia.
    destruct (in_dec Z.eq_dec given (sublist 0 done (order_of walk) ++ [given])) as [_ | absent]; [reflexivity |].
    exfalso. apply absent, in_app_iff. right. left. reflexivity.
  - rewrite upd_Znth_diff by lia. rewrite Znth_values_while by (assumption || lia). unfold value_while.
    destruct (in_dec Z.eq_dec chain (sublist 0 done (order_of walk))) as [before | not_before],
      (in_dec Z.eq_dec chain (sublist 0 done (order_of walk) ++ [given])) as [after | not_after]; try reflexivity.
    + exfalso. apply not_after, in_app_iff. left. exact before.
    + exfalso. apply in_app_iff in after. destruct after as [before | [same | nobody]]; [contradiction | | contradiction].
      congruence.
Qed.

Lemma values_while_all : forall pk_seed walk values, good_walk walk ->
  values_while pk_seed walk values (chain_count walk) = values_walked pk_seed walk values.
Proof.
  intros pk_seed walk values good. unfold values_while, values_walked. apply map_ext_in. intros chain inside.
  apply in_upto in inside. unfold value_while. rewrite sublist_same by (rewrite ?order_size by exact good; reflexivity).
  destruct (in_dec Z.eq_dec chain (order_of walk)) as [_ | absent]; [reflexivity |].
  exfalso. apply absent, (order_holds_every_chain walk chain good), inside.
Qed.

Lemma body_walk_chains : semax_body Vprog Gprog f_shrincs_walk_chains walk_chains_spec.
Proof.
  start_function. rename H into good, H0 into values_good.
  pose proof good as (struct_readable & bytes_readable & key_length & steps_length & some_chains & in_one_key & within).
  assert (few : forall chain, 0 <= chain < chain_count walk -> 0 <= steps_of walk chain <= 15)
    by (intros chain inside; apply (steps_few walk good chain inside)).
  pose proof (order_size walk good) as order_length.
  forward_call (v_sorted, walk_pointer, values_pointer, Tsh, values_share, pk_seed, walk, values).
  forward_call (v_walking_counts, walk_pointer, Tsh, walk).
  assert (nothing_made : sorted_at Tsh pk_seed walk values (order_of walk) (fun _ => 0) v_sorted
      |-- sorted_at Tsh pk_seed walk values (order_of walk) (made_after walk 0) v_sorted).
  { unfold sorted_at. Intros. entailer!. apply derives_refl'. do 2 f_equal. apply map_ext_in. intros chain member.
    rewrite Forall_forall in H1. specialize (H1 chain member). cbv beta in H1. specialize (few chain H1).
    f_equal. unfold made_after. lia. }
  sep_apply nothing_made. clear nothing_made.
  forward_for_simple_bound 15 (EX step : Z,
    PROP ()
    LOCAL (lvar _walking_counts (tarray tulong 15) v_walking_counts; lvar _sorted t_sorted_chains v_sorted; gvars gv;
           temp _hashes hashes; temp _walk walk_pointer; temp _values values_pointer)
    SEP (data_at Tsh (tarray tulong 15) (walking_counts walk (chain_count walk)) v_walking_counts;
         walk_at walk walk_pointer;
         sorted_at Tsh pk_seed walk values (order_of walk) (made_after walk step) v_sorted;
         bytes_at values_share (concat values) values_pointer; hashes_at hashes_share pk_seed hashes;
         constants_in_memory gv))%assert.
  { entailer!. }
  { rename i into step, H into step_range.
    assert (count_there : forall default : Inhabitant val, @Znth _ default step (walking_counts walk (chain_count walk))
        = Vlong (Int64.repr (walking_count (steps_of walk) (chain_count walk) step))).
    { intros default. unfold walking_counts. rewrite Znth_map by (rewrite upto_length; lia).
      rewrite Znth_upto by lia. reflexivity. }
    forward.
    { entailer!. rewrite (count_there _). exact I. }
    rewrite (count_there _).
    forward_call (v_sorted, hashes, Tsh, hashes_share, pk_seed, walk, values, step, gv).
    entailer!. }
  (* Every chain has made its steps: its value goes back to its place. *)
  set (block_at := fun chain => block_of pk_seed walk values chain (made_after walk 15 chain)).
  unfold sorted_at. Intros. rename H into fits, H1 into order_inside. clear H0. fold block_at.
  forward. rewrite order_length.
  pose proof (sorted_blocks pk_seed walk values (order_of walk) (made_after walk 15) good values_good order_inside)
    as blocks_whole. fold block_at in blocks_whole.
  replace (concat values) with (concat (values_while pk_seed walk values 0))
    by (rewrite <- values_while_none by assumption; reflexivity).
  forward_for_simple_bound (chain_count walk) (EX done : Z,
    PROP ()
    LOCAL (temp _chain_count (Vlong (Int64.repr (chain_count walk)));
           lvar _walking_counts (tarray tulong 15) v_walking_counts; lvar _sorted t_sorted_chains v_sorted; gvars gv;
           temp _hashes hashes; temp _walk walk_pointer; temp _values values_pointer)
    SEP (data_at Tsh (tarray tulong 15) (walking_counts walk (chain_count walk)) v_walking_counts;
         walk_at walk walk_pointer;
         bytes_at Tsh (concat (map block_at (order_of walk))) (blocks_of v_sorted);
         data_at_ Tsh (tarray tuchar (8960 - 64 * chain_count walk)) (offset_val (64 * chain_count walk) (blocks_of v_sorted));
         field_at Tsh t_sorted_chains (DOT _start_indexes)
           (filled (map (fun chain => Znth chain (walk_starts walk)) (order_of walk))) v_sorted;
         field_at Tsh t_sorted_chains (DOT _positions) (filled (map Byte.repr (order_of walk))) v_sorted;
         data_at_ Tsh (tarray tuchar 2240) (outputs_of v_sorted);
         field_at Tsh t_sorted_chains (DOT _count) (Vlong (Int64.repr (chain_count walk))) v_sorted;
         field_at Tsh t_sorted_chains (DOT _secrecy) (Vint (Int.repr 0)) v_sorted; spacer Tsh 11492 11496 v_sorted;
         bytes_at values_share (concat (values_while pk_seed walk values done)) values_pointer;
         hashes_at hashes_share pk_seed hashes; constants_in_memory gv))%assert.
  { entailer!. }
  { rename i into done, H into done_inside.
    set (chain := Znth done (order_of walk)).
    assert (chain_inside : 0 <= chain < chain_count walk)
      by (apply (order_holds_every_chain walk chain good), Znth_In; lia).
    pose proof (few chain chain_inside) as few_steps.
    assert (position_there : forall default : Inhabitant val, @Znth _ default done (filled (map Byte.repr (order_of walk)))
        = Vubyte (Byte.repr chain)).
    { intros default. unfold filled. rewrite Znth_app1 by (rewrite !Zlength_map; lia).
      rewrite !Znth_map by (rewrite ?Zlength_map; lia). reflexivity. }
    forward.
    { entailer!. rewrite (position_there _). simpl. rewrite Int.unsigned_repr by rep_lia. rep_lia. }
    rewrite (position_there _).
    pose proof (order_inside) as every_inside. pose proof values_good as [value_count value_lengths].
    rewrite Forall_Znth in value_lengths.
    assert (block_there : Znth done (map block_at (order_of walk))
        = padded_tail (step_address (walk_key walk) chain (start_of walk chain + steps_of walk chain)
            ++ value_after pk_seed walk values (steps_of walk chain) chain)).
    { rewrite Znth_map by lia. fold chain. unfold block_at.
      replace (made_after walk 15 chain) with (steps_of walk chain) by (unfold made_after; lia). reflexivity. }
    assert (reached_length : Zlength (value_after pk_seed walk values (steps_of walk chain) chain) = 16)
      by (unfold value_after; apply walked_length, value_lengths; lia).
    pose proof (values_while_length pk_seed walk values done good) as pieces_count.
    assert (pieces_whole : Forall (fun piece => Zlength piece = 16) (values_while pk_seed walk values done)).
    { apply Forall_Znth. intros other other_inside. rewrite Znth_values_while by (assumption || lia).
      apply value_while_length; assumption || lia. }
    sep_apply (piece_of_pieces_aside Tsh (map block_at (order_of walk)) 64 done
      (Znth done (map block_at (order_of walk))) (blocks_of v_sorted) blocks_whole
      ltac:(rewrite Zlength_map; lia) ltac:(rewrite Forall_Znth in blocks_whole; apply blocks_whole; rewrite Zlength_map; lia)).
    rewrite element_put_back by (rewrite Zlength_map; lia).
    sep_apply (piece_of_pieces_aside values_share (values_while pk_seed walk values done) 16 chain
      (value_after pk_seed walk values (steps_of walk chain) chain) values_pointer pieces_whole ltac:(lia) reached_length).
    assert (given : upd_Znth chain (values_while pk_seed walk values done)
          (value_after pk_seed walk values (steps_of walk chain) chain) = values_while pk_seed walk values (done + 1))
      by (unfold chain; apply values_while_next; assumption || lia).
    rewrite given, block_there. Intros.
    sep_apply (bytes_to_overwrite values_share (Znth chain (values_while pk_seed walk values done)) 16
      (offset_val (16 * chain) values_pointer)
      ltac:(rewrite Forall_Znth in pieces_whole; apply pieces_whole; lia)).
    forward_call (offset_val (16 * chain) values_pointer, offset_val (64 * done) (blocks_of v_sorted), values_share, Tsh,
      step_address (walk_key walk) chain (start_of walk chain + steps_of walk chain),
      value_after pk_seed walk values (steps_of walk chain) chain).
    { entailer!. unfold blocks_of. rewrite !field_address_offset by auto with field_compatible.
      match goal with values_fit : field_compatible _ _ (offset_val _ values_pointer) |- _ =>
        destruct values_fit as (is_a_pointer & _) end.
      assert (values_pointer_is : isptr values_pointer) by (destruct values_pointer; try contradiction; exact I).
      unfold Vubyte. rewrite Byte.unsigned_repr by rep_lia. simpl.
      unfold sem_add_ptr_int. rewrite sem_add_pi_ptr by (first [exact values_pointer_is | simpl; rep_lia]).
      simpl. rewrite ?offset_offset_val, Z.add_0_r, Z.add_0_l. reflexivity. }
    { apply step_address_length, key_length. }
    sep_apply (modus_ponens_wand (bytes_at values_share (value_after pk_seed walk values (steps_of walk chain) chain)
      (offset_val (16 * chain) values_pointer))).
    sep_apply (modus_ponens_wand (bytes_at Tsh (padded_tail
      (step_address (walk_key walk) chain (start_of walk chain + steps_of walk chain)
       ++ value_after pk_seed walk values (steps_of walk chain) chain)) (offset_val (64 * done) (blocks_of v_sorted)))).
    entailer!. }
  rewrite values_while_all by exact good.
  assert (forgotten : bytes_at Tsh (concat (map block_at (order_of walk))) (blocks_of v_sorted)
      * data_at_ Tsh (tarray tuchar (8960 - 64 * chain_count walk)) (offset_val (64 * chain_count walk) (blocks_of v_sorted))
      * field_at Tsh t_sorted_chains (DOT _start_indexes)
          (filled (map (fun chain => Znth chain (walk_starts walk)) (order_of walk))) v_sorted
      * field_at Tsh t_sorted_chains (DOT _positions) (filled (map Byte.repr (order_of walk))) v_sorted
      * data_at_ Tsh (tarray tuchar 2240) (outputs_of v_sorted)
      * field_at Tsh t_sorted_chains (DOT _count) (Vlong (Int64.repr (chain_count walk))) v_sorted
      * field_at Tsh t_sorted_chains (DOT _secrecy) (Vint (Int.repr 0)) v_sorted * spacer Tsh 11492 11496 v_sorted
      |-- data_at_ Tsh t_sorted_chains v_sorted).
  { eapply derives_trans;
      [| exact (sorted_forgotten Tsh pk_seed walk values (order_of walk) (made_after walk 15) v_sorted good values_good)].
    unfold sorted_at. rewrite order_length. fold block_at. entailer!. }
  sep_apply forgotten. clear forgotten.
  unfold walk_at. Intros. forward.
  forward_if (PROP ()
    LOCAL (lvar _walking_counts (tarray tulong 15) v_walking_counts; lvar _sorted t_sorted_chains v_sorted; gvars gv;
           temp _hashes hashes; temp _walk walk_pointer; temp _values values_pointer)
    SEP (data_at Tsh (tarray tulong 15) (walking_counts walk (chain_count walk)) v_walking_counts;
         walk_at walk walk_pointer; data_at_ Tsh t_sorted_chains v_sorted;
         bytes_at values_share (concat (values_walked pk_seed walk values)) values_pointer;
         hashes_at hashes_share pk_seed hashes; constants_in_memory gv))%assert.
  { discriminate. }
  { forward. unfold walk_at. entailer!. }
  entailer!.
Qed.
