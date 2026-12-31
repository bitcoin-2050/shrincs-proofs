(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The hashes of one block from the state of a key (src/engine.h): the first 16 bytes of the digest that one more
   compression gives, for as many independent blocks as there are. *)

Require Import VST.floyd.proofauto.
From ShrincsC Require Import library.
From ShrincsProofsC Require Import SpecificationSha256 ProgramSha256 ProgramStandardLibrary ProgramStream
  ProgramTweakable BigEndian Cells VerifEngine VerifDigest VerifAddresses.
Local Open Scope Z_scope.

(* ---- The functions that pass their blocks on ---- *)

Lemma body_compress_lane_sequences : semax_body Vprog Gprog f_shrincs_compress_lane_sequences
  compress_lane_sequences_spec.
Proof.
  start_function.
  forward_call (engine_pointer, states_pointer, blocks_pointer, engine_share, states_share, blocks_share, hashes, groups,
    Int.repr 0, gv).
  entailer!.
Qed.

Lemma body_compress_lanes : semax_body Vprog Gprog f_shrincs_compress_lanes compress_lanes_spec.
Proof.
  start_function.
  assert (one_group : concat (concat [blocks]) = concat blocks) by (cbn [concat]; rewrite app_nil_r; reflexivity).
  rewrite <- one_group.
  forward_call (engine_pointer, states_pointer, blocks_pointer, engine_share, states_share, blocks_share, hashes,
    [blocks], gv).
  rewrite one_group. entailer!.
Qed.

Lemma body_compress_block_of_engine : semax_body Vprog Gprog f_shrincs_compress_block compress_block_of_engine_spec.
Proof.
  start_function.
  forward_call (engine_pointer, state_pointer, block_pointer, engine_share, state_share, block_share, hash, block, 1,
    Int.repr 0, gv).
  assert (one_block : hash_blocks hash (byte_values block) = compress hash (block_words (byte_values block))).
  { unfold whole_block in H. rewrite Zlength_correct in H.
    unfold hash_blocks, byte_values. rewrite length_map. replace (length block) with 64%nat by lia.
    change (64 / 64)%nat with 1%nat. cbn [pieces fold_left].
    rewrite firstn_all2 by (rewrite length_map; lia). reflexivity. }
  rewrite one_block. entailer!.
Qed.

Lemma body_hash_engine_init : semax_body Vprog Gprog f_shrincs_hash_engine_init hash_engine_init_spec.
Proof.
  start_function. forward. forward. unfold engine_at. Exists engine (Int64.repr 0). entailer!.
Qed.

(* ---- The first four words of a state ---- *)

Lemma first_four_words : forall hash,
  first_words hash 4 = bytes_of (firstn 16 (digest_bytes hash)).
Proof. reflexivity. Qed.

Lemma body_truncated_digest : semax_body Vprog Gprog f_shrincs_truncated_digest truncated_digest_spec.
Proof.
  start_function.
  assert (words_length : Zlength (words_of hash) = 8) by reflexivity.
  assert (words_are : stored_words hash = map Vint (words_of hash)) by reflexivity.
  rewrite words_are. clear words_are.
  forward_for_simple_bound 4 (EX index : Z,
    PROP ()
    LOCAL (temp _output output; temp _state state_pointer)
    SEP (data_at output_share (tarray tuchar 16) (cells (first_words hash index) 16) output;
         data_at state_share t_state (map Vint (words_of hash)) state_pointer))%assert.
  - entailer!.
  - rename i into index, H into inside.
    pose proof (first_words_length hash index ltac:(lia)) as written_length.
    remember (words_of hash) as words eqn: words_are.
    forward.
    set (value := Znth index words).
    forward. forward. forward. forward.
    rewrite !Int.zero_ext_idem, (byte_of_word value 3 24), (byte_of_word value 2 16), (byte_of_word value 1 8),
      last_byte_of_word, cells_four_steps by lia.
    subst value words. rewrite <- one_more_word by lia.
    entailer!.
  - rewrite cells_full by (apply first_words_length; lia).
    rewrite first_four_words.
    assert (all_length : Zlength (bytes_of (firstn 16 (digest_bytes hash))) = 16) by reflexivity.
    rewrite (bytes_of_length output_share _ 16) by exact all_length.
    entailer!.
Qed.

(* ---- One to four blocks ---- *)

Lemma block_hash_length : forall start block, Zlength (block_hash start block) = 16.
Proof. reflexivity. Qed.

Lemma block_hashes_length : forall start blocks, Zlength (concat (map (block_hash start) blocks)) = 16 * Zlength blocks.
Proof.
  intros start blocks. induction blocks as [| block others induction_hypothesis]; [reflexivity |].
  cbn [map concat]. rewrite Zlength_app, Zlength_cons, induction_hypothesis, block_hash_length. lia.
Qed.

(* The states filled so far, then those not filled yet. *)
Definition states_filled (start : hash_words) (lane : Z) : list (list val) :=
  Zrepeat (stored_words start) lane ++ Zrepeat (Zrepeat Vundef 8) (4 - lane).

Lemma one_more_state : forall start lane, 0 <= lane < 4 ->
  Zlength (states_filled start lane) = 4 /\
  upd_Znth lane (states_filled start lane) (stored_words start) = states_filled start (lane + 1).
Proof. intros. unfold states_filled. split; list_solve. Qed.

(* The states used, and those left aside. *)
Lemma states_cut : forall (first second : list (list val)) used pointer,
  field_compatible (tarray t_state 4) [] pointer -> Zlength first = used -> Zlength second = 4 - used ->
  data_at Tsh (tarray t_state 4) (first ++ second) pointer
  = (data_at Tsh (tarray t_state used) first pointer
     * data_at Tsh (tarray t_state (4 - used)) second (offset_val (sizeof t_state * used) pointer))%logic.
Proof. intros first second used pointer. exact (array_cut_in_two Tsh t_state first second used 4 pointer). Qed.

(* Every lane starts from the same state. *)
Lemma same_starts : forall start lanes, 0 <= lanes ->
  Zlength (Zrepeat start lanes) = lanes /\ map stored_words (Zrepeat start lanes) = Zrepeat (stored_words start) lanes.
Proof.
  intros start lanes nonnegative. split; [rewrite Zlength_Zrepeat; lia |].
  unfold Zrepeat. apply map_repeat.
Qed.

Lemma output_of_a_lane : forall start blocks lane, 0 <= lane < Zlength blocks ->
  bytes_of (firstn 16 (digest_bytes (Znth lane (compress_group (Zrepeat start (Zlength blocks)) blocks))))
  = block_hash start (Znth lane blocks).
Proof.
  intros start blocks lane inside.
  rewrite Znth_compress_group by (rewrite ?Zlength_Zrepeat; lia).
  unfold lane_compressed. rewrite Znth_Zrepeat by lia. reflexivity.
Qed.

(* The outputs of the first `lane` blocks. *)
Definition outputs_done (start : hash_words) (blocks : list (list byte)) (lane : Z) : list byte :=
  concat (map (block_hash start) (sublist 0 lane blocks)).

Lemma one_more_output : forall start blocks lane, 0 <= lane < Zlength blocks ->
  Zlength (outputs_done start blocks lane) = 16 * lane /\
  outputs_done start blocks (lane + 1) = outputs_done start blocks lane ++ block_hash start (Znth lane blocks).
Proof.
  intros start blocks lane inside. unfold outputs_done. split.
  - rewrite block_hashes_length, Zlength_sublist by lia. lia.
  - rewrite (sublist_split 0 lane (lane + 1)), (sublist_len_1 lane) by lia.
    rewrite map_app, concat_app. cbn [map concat]. rewrite app_nil_r. reflexivity.
Qed.

Lemma body_hash_lanes_from_state : semax_body Vprog Gprog f_shrincs_hash_lanes_from_state hash_lanes_from_state_spec.
Proof.
  start_function. rename H into lanes_range, H0 into blocks_whole.
  forward_for_simple_bound (Zlength blocks) (EX lane : Z,
    PROP ()
    LOCAL (lvar _states (tarray t_state 4) v_states; gvars gv; temp _hashing engine_pointer;
           temp _start_state state_pointer; temp _blocks blocks_pointer;
           temp _lane_count (Vlong (Int64.repr (Zlength blocks))); temp _outputs outputs;
           temp _secrecy (Vint (Int.repr 0)))
    SEP (data_at Tsh (tarray t_state 4) (states_filled start lane) v_states;
         engine_at engine_share engine_pointer; data_at state_share t_state (stored_words start) state_pointer;
         bytes_at blocks_share (concat blocks) blocks_pointer;
         data_at_ outputs_share (tarray tuchar (16 * Zlength blocks)) outputs; constants_in_memory gv))%assert.
  - entailer!.
  - rename i into lane, H into inside.
    destruct (one_more_state start lane ltac:(lia)) as [filled_length one_more].
    sep_apply (array_element_aside Tsh t_state 4 lane (states_filled start lane) v_states (conj eq_refl I) ltac:(lia)
      filled_length).
    Intros.
    forward_call (offset_val (sizeof t_state * lane) v_states, state_pointer, Tsh, state_share, start).
    sep_apply (element_given_back Tsh t_state 4 lane (states_filled start lane) _ v_states _ one_more).
    entailer!.
  - destruct (same_starts start (Zlength blocks) ltac:(lia)) as [starts_length starts_words].
    set (starts := Zrepeat start (Zlength blocks)) in *.
    assert_PROP (field_compatible (tarray t_state 4) [] v_states) as fits by entailer!.
    assert (used_length : Zlength (map stored_words starts) = Zlength blocks) by (rewrite Zlength_map; exact starts_length).
    assert (unused_length : Zlength (Zrepeat (Zrepeat Vundef 8) (4 - Zlength blocks)) = 4 - Zlength blocks)
      by (rewrite Zlength_Zrepeat; lia).
    unfold states_filled. rewrite <- starts_words.
    rewrite (states_cut _ _ (Zlength blocks) v_states fits used_length unused_length).
    Intros.
    forward_call (engine_pointer, v_states, blocks_pointer, engine_share, Tsh, blocks_share, starts, blocks, gv).
    { rewrite starts_length. entailer!. }
    { rewrite starts_length. cancel. }
    rewrite starts_length.
    set (results := compress_group starts blocks) in *.
    assert (results_length : Zlength (map stored_words results) = Zlength blocks)
      by (unfold results; rewrite Zlength_map, compress_group_length; lia).
    set (unused := data_at Tsh (tarray t_state (4 - Zlength blocks)) _ _).
    forward_for_simple_bound (Zlength blocks) (EX lane : Z,
      PROP ()
      LOCAL (lvar _states (tarray t_state 4) v_states; gvars gv; temp _hashing engine_pointer;
             temp _start_state state_pointer; temp _blocks blocks_pointer;
             temp _lane_count (Vlong (Int64.repr (Zlength blocks))); temp _outputs outputs;
             temp _secrecy (Vint (Int.repr 0)))
      SEP (data_at Tsh (tarray t_state (Zlength blocks)) (map stored_words results) v_states; unused;
           engine_at engine_share engine_pointer; data_at state_share t_state (stored_words start) state_pointer;
           bytes_at blocks_share (concat blocks) blocks_pointer;
           bytes_at outputs_share (outputs_done start blocks lane) outputs;
           data_at_ outputs_share (tarray tuchar (16 * Zlength blocks - 16 * lane)) (offset_val (16 * lane) outputs);
           constants_in_memory gv))%assert.
    + unfold outputs_done. rewrite sublist_nil. cbn [map concat].
      sep_apply (nothing_written outputs_share (16 * Zlength blocks) outputs ltac:(lia)).
      rewrite Z.mul_0_r. entailer!.
    + rename i into lane, H into inside.
      destruct (one_more_output start blocks lane inside) as [written_length one_more].
      rewrite (next_cells outputs_share 16 (16 * Zlength blocks) (16 * lane) outputs) by lia.
      sep_apply (array_element_aside Tsh t_state (Zlength blocks) lane (map stored_words results) v_states
        (conj eq_refl I) ltac:(lia) results_length).
      Intros.
      rewrite (Znth_map _ stored_words) by (rewrite Zlength_map in results_length; lia).
      forward_call (offset_val (16 * lane) outputs, offset_val (sizeof t_state * lane) v_states, outputs_share, Tsh,
        Znth lane results).
      { entailer!. simpl. rewrite offset_offset_val, Z.add_0_r. reflexivity. }
      assert (output_is : bytes_of (firstn 16 (digest_bytes (Znth lane results))) = block_hash start (Znth lane blocks))
        by (apply output_of_a_lane; exact inside).
      rewrite output_is.
      sep_apply (bytes_joined outputs_share (outputs_done start blocks lane) (block_hash start (Znth lane blocks))
        (16 * lane) outputs written_length).
      rewrite <- one_more.
      assert (put_back : upd_Znth lane (map stored_words results) (stored_words (Znth lane results))
          = map stored_words results).
      { rewrite <- (Znth_map lane stored_words) by (rewrite Zlength_map in results_length; lia).
        apply element_put_back. lia. }
      sep_apply (element_given_back Tsh t_state (Zlength blocks) lane (map stored_words results) _ v_states _ put_back).
      replace (16 * (lane + 1)) with (16 * lane + 16) by lia.
      entailer!.
    + (* The values are public. *)
      forward_if (
        PROP ()
        LOCAL (lvar _states (tarray t_state 4) v_states; gvars gv; temp _hashing engine_pointer;
               temp _start_state state_pointer; temp _blocks blocks_pointer;
               temp _lane_count (Vlong (Int64.repr (Zlength blocks))); temp _outputs outputs)
        SEP (data_at Tsh (tarray t_state (Zlength blocks)) (map stored_words results) v_states; unused;
             engine_at engine_share engine_pointer; data_at state_share t_state (stored_words start) state_pointer;
             bytes_at blocks_share (concat blocks) blocks_pointer;
             bytes_at outputs_share (outputs_done start blocks (Zlength blocks)) outputs;
             data_at_ outputs_share (tarray tuchar (16 * Zlength blocks - 16 * Zlength blocks))
               (offset_val (16 * Zlength blocks) outputs);
             constants_in_memory gv)).
      * discriminate.
      * forward. entailer!.
      * sep_apply (everything_written outputs_share (16 * Zlength blocks) (16 * Zlength blocks) outputs eq_refl).
        unfold outputs_done. rewrite sublist_same by lia.
        assert (states_joined : data_at Tsh (tarray t_state (Zlength blocks)) (map stored_words results) v_states * unused
            |-- data_at_ Tsh (tarray t_state 4) v_states).
        { unfold unused. rewrite <- (states_cut _ _ (Zlength blocks) v_states fits results_length unused_length).
          apply data_at_data_at_. }
        sep_apply states_joined.
        entailer!.
Qed.

(* ---- Any number of blocks ---- *)

(* The blocks from `first` to `first + lanes`. *)
Definition group_from (first lanes : Z) (blocks : list (list byte)) : list (list byte) :=
  sublist first (first + lanes) blocks.

(* The memory of the blocks on both sides of a group. *)
Definition blocks_around (blocks_share : share) (first lanes : Z) (blocks : list (list byte)) (pointer : val) : mpred :=
  (bytes_at blocks_share (concat (sublist 0 first blocks)) pointer
   * bytes_at blocks_share (concat (sublist (first + lanes) (Zlength blocks) blocks))
       (offset_val (64 * (first + lanes)) pointer))%logic.

Lemma group_facts : forall start blocks first lanes, Forall whole_block blocks -> 0 <= first -> 0 <= lanes ->
  first + lanes <= Zlength blocks ->
  Zlength (group_from first lanes blocks) = lanes /\ Forall whole_block (group_from first lanes blocks) /\
  Zlength (outputs_done start blocks first) = 16 * first /\
  outputs_done start blocks first ++ concat (map (block_hash start) (group_from first lanes blocks))
  = outputs_done start blocks (first + lanes).
Proof.
  intros start blocks first lanes whole first_nonnegative lanes_nonnegative inside. unfold group_from, outputs_done.
  split; [| split; [| split]].
  - rewrite Zlength_sublist by lia. lia.
  - apply Forall_sublist. exact whole.
  - rewrite block_hashes_length, Zlength_sublist by lia. lia.
  - rewrite (sublist_split 0 first (first + lanes)) by lia. rewrite map_app, concat_app. reflexivity.
Qed.

Lemma group_aside : forall blocks_share blocks first lanes pointer, Forall whole_block blocks -> 0 <= first ->
  0 <= lanes -> first + lanes <= Zlength blocks ->
  bytes_at blocks_share (concat blocks) pointer
  = (bytes_at blocks_share (concat (group_from first lanes blocks)) (offset_val (64 * first) pointer)
     * blocks_around blocks_share first lanes blocks pointer)%logic.
Proof.
  intros blocks_share blocks first lanes pointer whole first_nonnegative lanes_nonnegative inside.
  unfold group_from, blocks_around.
  assert (blocks_cut : concat blocks = concat (sublist 0 first blocks) ++ concat (sublist first (first + lanes) blocks)
      ++ concat (sublist (first + lanes) (Zlength blocks) blocks)).
  { rewrite <- !concat_app, <- !sublist_split, sublist_same by lia. reflexivity. }
  assert (before_length : Zlength (concat (sublist 0 first blocks)) = 64 * first).
  { rewrite concat_length by (apply Forall_sublist; exact whole). rewrite Zlength_sublist by lia. lia. }
  assert (group_length : Zlength (concat (sublist first (first + lanes) blocks)) = 64 * lanes).
  { rewrite concat_length by (apply Forall_sublist; exact whole). rewrite Zlength_sublist by lia. lia. }
  rewrite blocks_cut at 1. rewrite !bytes_at_app, before_length, group_length, offset_offset_val.
  replace (64 * first + 64 * lanes) with (64 * (first + lanes)) by lia.
  apply pred_ext; cancel.
Qed.

(* The memory once the first `first` blocks are hashed. *)
Definition first_blocks_hashed (blocks_share outputs_share : share) (start : hash_words) (blocks : list (list byte))
    (first : Z) (blocks_pointer outputs : val) : mpred :=
  (bytes_at blocks_share (concat blocks) blocks_pointer
   * bytes_at outputs_share (outputs_done start blocks first) outputs
   * data_at_ outputs_share (tarray tuchar (16 * Zlength blocks - 16 * first)) (offset_val (16 * first) outputs))%logic.

Lemma no_block_hashed : forall blocks_share outputs_share start blocks blocks_pointer outputs,
  bytes_at blocks_share (concat blocks) blocks_pointer
  * data_at_ outputs_share (tarray tuchar (16 * Zlength blocks)) outputs
  |-- first_blocks_hashed blocks_share outputs_share start blocks 0 blocks_pointer outputs.
Proof.
  intros. pose proof (Zlength_nonneg blocks). unfold first_blocks_hashed, outputs_done.
  rewrite sublist_nil, Z.mul_0_r. cbn [map concat].
  sep_apply (nothing_written outputs_share (16 * Zlength blocks) outputs ltac:(lia)). cancel.
Qed.

Lemma every_block_hashed : forall blocks_share outputs_share start blocks first blocks_pointer outputs,
  first = Zlength blocks ->
  first_blocks_hashed blocks_share outputs_share start blocks first blocks_pointer outputs
  |-- bytes_at blocks_share (concat blocks) blocks_pointer
      * bytes_at outputs_share (concat (map (block_hash start) blocks)) outputs.
Proof.
  intros. subst first. unfold first_blocks_hashed, outputs_done. rewrite sublist_same by lia.
  sep_apply (everything_written outputs_share (16 * Zlength blocks) (16 * Zlength blocks) outputs eq_refl). cancel.
Qed.

(* What a group takes from it, and what a group gives back. *)
Lemma group_taken : forall blocks_share outputs_share start blocks first lanes blocks_pointer outputs,
  Forall whole_block blocks -> 0 <= first -> 0 <= lanes -> first + lanes <= Zlength blocks ->
  first_blocks_hashed blocks_share outputs_share start blocks first blocks_pointer outputs
  |-- bytes_at blocks_share (concat (group_from first lanes blocks)) (offset_val (64 * first) blocks_pointer)
      * data_at_ outputs_share (tarray tuchar (16 * lanes)) (offset_val (16 * first) outputs)
      * (bytes_at blocks_share (concat (group_from first lanes blocks)) (offset_val (64 * first) blocks_pointer)
         * bytes_at outputs_share (concat (map (block_hash start) (group_from first lanes blocks)))
             (offset_val (16 * first) outputs)
         -* first_blocks_hashed blocks_share outputs_share start blocks (first + lanes) blocks_pointer outputs).
Proof.
  intros blocks_share outputs_share start blocks first lanes blocks_pointer outputs whole first_nonnegative
    lanes_nonnegative inside.
  destruct (group_facts start blocks first lanes whole first_nonnegative lanes_nonnegative inside)
    as (_ & _ & written_length & one_more).
  unfold first_blocks_hashed.
  rewrite (group_aside blocks_share blocks first lanes blocks_pointer) by assumption.
  rewrite (next_cells outputs_share (16 * lanes) (16 * Zlength blocks) (16 * first) outputs) by lia.
  replace (16 * first + 16 * lanes) with (16 * (first + lanes)) by lia.
  rewrite <- one_more, bytes_at_app, written_length.
  cancel. apply -> wand_sepcon_adjoint. cancel.
Qed.

Lemma group_hashed : forall blocks_share outputs_share start blocks first lanes blocks_pointer outputs,
  bytes_at blocks_share (concat (group_from first lanes blocks)) (offset_val (64 * first) blocks_pointer)
  * bytes_at outputs_share (concat (map (block_hash start) (group_from first lanes blocks)))
      (offset_val (16 * first) outputs)
  * (bytes_at blocks_share (concat (group_from first lanes blocks)) (offset_val (64 * first) blocks_pointer)
     * bytes_at outputs_share (concat (map (block_hash start) (group_from first lanes blocks)))
         (offset_val (16 * first) outputs)
     -* first_blocks_hashed blocks_share outputs_share start blocks (first + lanes) blocks_pointer outputs)
  |-- first_blocks_hashed blocks_share outputs_share start blocks (first + lanes) blocks_pointer outputs.
Proof. intros. apply modus_ponens_wand. Qed.

(* One call, on the group of `lanes` blocks that starts at `first`. *)
Ltac hash_one_group first lanes blocks_whole :=
  match goal with
  | |- context [first_blocks_hashed ?blocks_share ?outputs_share ?start ?blocks first ?blocks_pointer ?outputs] =>
    match goal with
    | |- context [engine_at ?engine_share ?engine_pointer] =>
      match goal with
      | |- context [data_at ?state_share t_state (stored_words start) ?state_pointer] =>
        match goal with
        | |- context [constants_in_memory ?gv] =>
          let group_length := fresh "group_length" in
          let group_whole := fresh "group_whole" in
          destruct (group_facts start blocks first lanes blocks_whole ltac:(lia) ltac:(lia) ltac:(lia))
            as (group_length & group_whole & _ & _);
          sep_apply (group_taken blocks_share outputs_share start blocks first lanes blocks_pointer outputs blocks_whole
            ltac:(lia) ltac:(lia) ltac:(lia));
          Intros;
          forward_call (engine_pointer, state_pointer, offset_val (64 * first) blocks_pointer,
            offset_val (16 * first) outputs, engine_share, state_share, blocks_share, outputs_share, start,
            group_from first lanes blocks, gv);
          [ solve [entailer!; rewrite ?group_length; reflexivity]
          | solve [rewrite group_length; cancel]
          | sep_apply (group_hashed blocks_share outputs_share start blocks first lanes blocks_pointer outputs) ]
        end
      end
    end
  end.

Lemma small_numbers_compared : forall left number, 0 <= left < 4 -> 0 <= number < 4 ->
  Int64.eq (Int64.repr left) (Int64.repr number) = (left =? number).
Proof.
  intros. unfold Int64.eq. rewrite !Int64.unsigned_repr by rep_lia.
  destruct (zeq left number) as [same | different]; symmetry; [apply Z.eqb_eq | apply Z.eqb_neq]; assumption.
Qed.

Lemma condition_met : forall condition : bool,
  typed_true tint (if condition then Vtrue else Vfalse) -> condition = true.
Proof. intros [|] met; [reflexivity | discriminate met]. Qed.

Lemma condition_not_met : forall condition : bool,
  typed_false tint (if condition then Vtrue else Vfalse) -> condition = false.
Proof. intros [|] not_met; [discriminate not_met | reflexivity]. Qed.

Lemma body_hash_from_state : semax_body Vprog Gprog f_shrincs_hash_from_state hash_from_state_spec.
Proof.
  start_function. rename H into blocks_whole.
  assert_PROP (64 * Zlength blocks <= Int64.max_unsigned) as few_blocks.
  { sep_apply (bytes_at_bound blocks_share (concat blocks) blocks_pointer). rewrite concat_length by assumption.
    entailer!. }
  assert_PROP (isptr blocks_pointer /\ isptr outputs) as somewhere by (unfold bytes_at; entailer!).
  destruct somewhere as [blocks_somewhere outputs_somewhere].
  pose proof (Zlength_nonneg blocks) as count_nonnegative.
  sep_apply (no_block_hashed blocks_share outputs_share start blocks blocks_pointer outputs).
  forward.
  forward_loop (EX first : Z,
    PROP (0 <= first <= Zlength blocks)
    LOCAL (temp _done (Vlong (Int64.repr first)); gvars gv; temp _hashing engine_pointer;
           temp _start_state state_pointer; temp _blocks blocks_pointer;
           temp _block_count (Vlong (Int64.repr (Zlength blocks))); temp _outputs outputs;
           temp _secrecy (Vint (Int.repr 0)))
    SEP (engine_at engine_share engine_pointer; data_at state_share t_state (stored_words start) state_pointer;
         first_blocks_hashed blocks_share outputs_share start blocks first blocks_pointer outputs;
         constants_in_memory gv))%assert
    break: (EX first : Z,
    PROP (0 <= first <= Zlength blocks; Zlength blocks < first + 4)
    LOCAL (temp _done (Vlong (Int64.repr first)); gvars gv; temp _hashing engine_pointer;
           temp _start_state state_pointer; temp _blocks blocks_pointer;
           temp _block_count (Vlong (Int64.repr (Zlength blocks))); temp _outputs outputs;
           temp _secrecy (Vint (Int.repr 0)))
    SEP (engine_at engine_share engine_pointer; data_at state_share t_state (stored_words start) state_pointer;
         first_blocks_hashed blocks_share outputs_share start blocks first blocks_pointer outputs;
         constants_in_memory gv))%assert.
  - Exists 0. entailer!.
  - Intros first. rename H into first_range.
    forward_if.
    + rewrite add64_repr, !Int64.unsigned_repr in H by rep_lia. rename H into four_left.
      hash_one_group first 4 blocks_whole.
      forward. Exists (first + 4). rewrite add64_repr. entailer!.
    + rewrite add64_repr, !Int64.unsigned_repr in H by rep_lia.
      forward. Exists first. entailer!.
  - Intros first. rename H into first_range, H0 into last_group.
    forward.
    rewrite sub64_repr.
    forward_if (
      PROP ()
      LOCAL (temp _t'1 (Val.of_bool ((Zlength blocks - first =? 3) || (Zlength blocks - first =? 2)));
             temp _remainder (Vlong (Int64.repr (Zlength blocks - first)));
             temp _done (Vlong (Int64.repr first)); gvars gv; temp _hashing engine_pointer;
             temp _start_state state_pointer; temp _blocks blocks_pointer;
             temp _block_count (Vlong (Int64.repr (Zlength blocks))); temp _outputs outputs;
             temp _secrecy (Vint (Int.repr 0)))
      SEP (engine_at engine_share engine_pointer; data_at state_share t_state (stored_words start) state_pointer;
           first_blocks_hashed blocks_share outputs_share start blocks first blocks_pointer outputs;
           constants_in_memory gv)).
    + change (Int.unsigned (Int.repr 3)) with 3 in H. rewrite small_numbers_compared in H by lia.
      forward. entailer!. rewrite H. reflexivity.
    + assert (not_three : Zlength blocks - first <> 3) by (intro three; apply H; rewrite three; reflexivity).
      apply Z.eqb_neq in not_three.
      forward. entailer!. rewrite not_three.
      destruct (zeq (Zlength blocks - first) 2) as [two | not_two].
      * rewrite two. reflexivity.
      * rewrite (proj2 (Z.eqb_neq _ _) not_two). reflexivity.
    + forward_if (
        PROP (Zlength blocks - first <> 3; Zlength blocks - first <> 2)
        LOCAL (temp _remainder (Vlong (Int64.repr (Zlength blocks - first)));
               temp _done (Vlong (Int64.repr first)); gvars gv; temp _hashing engine_pointer;
               temp _start_state state_pointer; temp _blocks blocks_pointer; temp _outputs outputs;
               temp _secrecy (Vint (Int.repr 0)))
        SEP (engine_at engine_share engine_pointer; data_at state_share t_state (stored_words start) state_pointer;
             first_blocks_hashed blocks_share outputs_share start blocks first blocks_pointer outputs;
             constants_in_memory gv)).
      * (* Three blocks, or two. *)
        apply condition_met, orb_true_iff in H. rewrite !Z.eqb_eq in H. rename H into three_or_two.
        hash_one_group first (Zlength blocks - first) blocks_whole.
        forward.
        sep_apply (every_block_hashed blocks_share outputs_share start blocks (first + (Zlength blocks - first))
          blocks_pointer outputs ltac:(lia)).
        entailer!.
      * rename H into neither. apply condition_not_met, orb_false_iff in neither. rewrite !Z.eqb_neq in neither.
        forward. entailer!.
      * Intros. rename H into not_three, H0 into not_two.
        forward_if.
        -- change (Int.unsigned (Int.repr 1)) with 1 in H. rewrite small_numbers_compared in H by lia.
           apply Z.eqb_eq in H. rename H into one_left.
           hash_one_group first 1 blocks_whole.
           sep_apply (every_block_hashed blocks_share outputs_share start blocks (first + 1) blocks_pointer outputs
             ltac:(lia)).
           entailer!.
        -- assert (not_one : Zlength blocks - first <> 1) by (intro one; apply H; rewrite one; reflexivity).
           forward.
           sep_apply (every_block_hashed blocks_share outputs_share start blocks first blocks_pointer outputs
             ltac:(lia)).
           entailer!.
Qed.
