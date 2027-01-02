(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The other functions whose loops end for a reason of their own, and those that lead to them: two lanes at a time,
   the bits of a number, the chains that are walked together. *)

From Stdlib Require Import List Lia ZArith Bool.
From compcert Require Import Coqlib Maps Integers Values AST Memory Globalenvs Ctypes Cop Clight Clightdefs.
From ShrincsC Require Import library.
From ShrincsProofsC Require Import Ends EndsRules EndsChecker EndsBounds EndsBlocks.
Import ListNotations.
Local Open Scope Z_scope.

(* ---- shrincs_portable_lanes: two by two ---- *)

(* `lane` is even: `lane + 1` does not start again from zero, and when it is below the count neither does `lane + 2`. *)
Lemma portable_lanes_ends : forall ge, holds_the_library ge ->
  Forall (is_known_to_end ge) [(_shrincs_compress_block_portable, []); (_shrincs_compress_two_blocks_portable, [])] ->
  function_ends ge (Internal f_shrincs_portable_lanes) anything anything.
Proof.
  intros ge library known_ends. apply function_body_ends. intros arguments m e le m' _ entry fewer declared back.
  apply sequence_ends, set_ends. intros zero zero_is. apply zero_as_long in zero_is. subst zero.
  apply sequence_ends. apply loop_ends with (left := Int64.max_unsigned)
    (known := fun left le1 m1 => no_new_permission m' m1 /\ exists lane, le1!_lane = Some (Vlong lane) /\
      Z.even (Int64.unsigned lane) = true /\ left = Int64.max_unsigned - Int64.unsigned lane).
  2: { split; [apply permissions_kept |]. exists Int64.zero. split; [apply PTree.gss | split; reflexivity]. }
  intros left le1 m1 [so_far [lane [lane_is [even left_is]]]] after_body.
  apply sequence_ends, if_ends. intros value is_true evaluated says. destruct is_true.
  - apply skip_ends. simpl falls.
    destruct (binary_value _ _ _ _ _ _ _ _ _ evaluated) as [next [limit [next_is [_ compared]]]].
    destruct (binary_value _ _ _ _ _ _ _ _ _ next_is) as [current [one [current_is [one_is added]]]].
    apply temporary_value in current_is. apply constant_value in one_is. subst one.
    destruct (add_to_long _ _ _ _ _ added) as [same [same_is next_shape]]. subst current next.
    rewrite lane_is in current_is. injection current_is as current_is. subst same.
    destruct (compared_longs _ _ _ _ _ _ (or_introl eq_refl) compared says) as [low [high [low_is [_ [_ below]]]]].
    injection low_is as low_is. subst low. specialize (below eq_refl).
    change (Int64.repr (Int.unsigned (Int.repr 1))) with (Int64.repr 1) in below.
    pose proof (Int64.unsigned_range_2 lane) as lane_range. pose proof (Int64.unsigned_range_2 high) as high_range.
    assert (not_last : Int64.unsigned lane <> Int64.max_unsigned) by (intros last; rewrite last in even; discriminate even).
    unfold Int64.add in below. change (Int64.unsigned (Int64.repr 1)) with 1 in below. rewrite Int64.unsigned_repr in below by lia.
    assert (two_more : Int64.unsigned (Int64.add lane (Int64.repr 2)) = Int64.unsigned lane + 2).
    { unfold Int64.add. change (Int64.unsigned (Int64.repr 2)) with 2. apply Int64.unsigned_repr. lia. }
    assert (next_turn : forall le2 m2, quiet [] le1 m1 le2 m2 -> after_body le2 m2).
    { intros le2 m2 [same fewer2]. unfold after_body. apply set_ends. intros sum sum_is.
      destruct (binary_value _ _ _ _ _ _ _ _ _ sum_is) as [current [two [current_is [two_is added_again]]]].
      apply temporary_value in current_is. apply constant_value in two_is. subst two.
      rewrite same, lane_is in current_is by (simpl; tauto). injection current_is as current_is. subst current.
      destruct (add_to_long _ _ _ _ _ added_again) as [same_lane [same_is sum_shape]].
      injection same_is as same_is. subst same_lane sum.
      change (Int64.repr (Int.unsigned (Int.repr 2))) with (Int64.repr 2).
      exists (left - 2). split; [lia |]. split; [eapply permissions_chain; eassumption |].
      eexists. split; [apply PTree.gss |]. rewrite two_more. split; [rewrite Z.even_add, even; reflexivity | lia]. }
    eapply weaker_ways_out; [checked known_ends; exact (its_memsets _ library) | exact next_turn | | exact next_turn |]; simpl.
    + intros le2 m2 [_ fewer2].
      eapply checked_last; [exact (its_memsets _ library) | exact known_ends | exact declared | vm_compute; reflexivity |].
      intros last fewer_last. split; [| exact I]. eauto using permissions_chain.
    + intros last [never _]. discriminate never.
  - apply break_ends. simpl.
    eapply checked_last; [exact (its_memsets _ library) | exact known_ends | exact declared | vm_compute; reflexivity |].
    intros last fewer_last. split; [| exact I]. eapply permissions_chain; eassumption.
Qed.

(* ---- shrincs_base_2b: eight bits at a time ---- *)

Definition most_bits_per_value : Z := 32.

Lemma base_2b_ends : forall ge, holds_the_library ge ->
  function_ends ge (Internal f_shrincs_base_2b)
    (fun arguments _ => Forall (within arguments) [(4%nat, most_bits_per_value)]) anything.
Proof.
  intros ge library. pose proof (Forall_nil (is_known_to_end ge)) as known_ends.
  apply function_body_ends. intros arguments m e le m' accepted entry fewer declared back.
  inversion entry as [_ _ _ _ bound].
  destruct arguments as [| values [| out_count [| bytes [| byte_count [| bits [| extra others]]]]]]; try discriminate bound.
  injection bound as le_is. assert (bits_are : le!_bits_per_value = Some bits) by (subst le; reflexivity). clear le_is entry.
  inversion accepted as [| limit limits [given [given_is [few _]]] _]; subst.
  simpl in given_is, few. injection given_is as given_is. subst given.
  set (temporaries := [_next_byte; _accumulator; _accumulated_bits; _value_mask; _i; _byte; _t'1; _t'2]).
  do 5 (eapply checked_then; [exact (its_memsets _ library) | exact known_ends | exact declared | vm_compute; reflexivity | |
    simpl; auto | simpl; auto]; let le_before := fresh "le_before" in let m_before := fresh "m_before" in
    let quiet_before := fresh "quiet_before" in intros le_before m_before quiet_before;
    eapply quiet_more with (more := temporaries) in quiet_before; [| included]).
  match goal with |- statement_ends _ _ _ ?now ?memory _ => assert (so_far : quiet temporaries le m' now memory)
    by (repeat (eapply quiet_chain; [eassumption |]); apply quiet_from_start); remember now as le0; remember memory as m0 end.
  eapply weaker_ways_out with (strong := quiet_ways temporaries false le m').
  2, 3, 4: simpl; auto.
  3: { intros last [never _]. discriminate never. }
  2: { intros le' last [_ fewer_last]. split; [exact fewer_last | exact I]. }
  eapply counting_loop_ends; [vm_compute; reflexivity | included | | exact so_far].
  intros le1 m1 before. apply quiet_sequence; [| intros le2 m2 _;
    eapply quiet_ways_more; [checked known_ends; exact (its_memsets _ library) | included | auto]].
  (* The bits are counted up to those of one value. *)
  set (written_here := [_t'2; _t'1; _byte; _next_byte; _accumulator; _accumulated_bits]).
  eapply quiet_ways_more with (ids := written_here) (may_return := false); [| included | auto].
  set (still_missing := fun environment : temp_env => match environment!_accumulated_bits with
    | Some held => Z.max 0 (most_bits_per_value - number held) | None => 0 end).
  apply loop_ends with (left := still_missing le1)
    (known := fun left le2 m2 => quiet written_here le1 m1 le2 m2 /\ left = still_missing le2); [| split; [apply quiet_from_start | reflexivity]].
  intros left le2 m2 [inside left_is] after_body.
  apply sequence_ends. eapply guard_ends with (counter := _accumulated_bits) (kind := tuint); [reflexivity | | simpl; auto].
  intros held held_is form [condition [bound_expression [limit [same [condition_is [limit_is below]]]]]].
  injection same as same. rewrite condition_is in same. injection same as same. subst bound_expression.
  apply temporary_value in limit_is.
  assert (limit = bits).
  { rewrite (proj1 inside), (proj1 before) in limit_is by (simpl; intuition discriminate). congruence. }
  subst limit. destruct form as [[wrong _] | [_ [held_word held_shape]]]; [discriminate wrong |]. subst held. simpl number in below.
  simpl falls. clear condition condition_is. apply sequence_ends, sequence_ends, if_ends. intros chosen is_true _ _.
  destruct is_true; [apply sequence_ends, set_ends; intros read _ |]; apply set_ends; intros next_bits _;
    simpl falls; apply set_ends; intros byte _; simpl falls; apply sequence_ends, set_ends; intros next_byte _;
    simpl falls; apply sequence_ends, set_ends; intros accumulator _; simpl falls; apply set_ends; intros sum sum_is;
    simpl falls; unfold after_body; apply skip_ends; simpl falls.
  all: destruct (binary_value _ _ _ _ _ _ _ _ _ sum_is) as [current [eight [current_is [eight_is added]]]];
    apply temporary_value in current_is; apply constant_value in eight_is; subst eight;
    repeat rewrite PTree.gso in current_is by discriminate; rewrite held_is in current_is;
    injection current_is as current_is; subst current;
    destruct (add_to_word _ _ _ _ _ added) as [same [same_is sum_shape]]; injection same_is as same_is; subst same sum.
  all: eexists; split; [| split; [| reflexivity]].
  all: try (split; [| exact (proj2 inside)]; intros id other; repeat rewrite PTree.gso by (intros written_id; apply other; subst id; simpl; tauto);
    exact (proj1 inside id other)).
  all: subst left; unfold still_missing; rewrite PTree.gss, held_is; simpl number; unfold most_bits_per_value in *;
    unfold Int.add; change (Int.unsigned (Int.repr 8)) with 8; pose proof (Int.unsigned_range held_word);
    rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295; lia); lia.
Qed.

(* ---- The count of blocks, handed from function to function ---- *)

Lemma long_cast : forall value m cast, sem_cast value tulong tulong m = Some cast -> cast = value.
Proof. intros value m cast cast_is. destruct value; try discriminate cast_is; injection cast_is; auto. Qed.

(* One function gives the next one its own count and its own place for the digests. *)
Lemma handed_on : forall ge e le m arguments types values (count_at outputs_at : nat) count outputs block_type
    (own : list val) (own_count own_outputs : nat) m0,
  eval_exprlist ge e le m arguments types values ->
  nth_error arguments count_at = Some (Etempvar _block_count tulong) -> nth_error types count_at = Some tulong ->
  nth_error arguments outputs_at = Some (Etempvar _outputs (tptr block_type)) -> nth_error types outputs_at = Some (tptr block_type) ->
  nth_error own own_count = Some count -> nth_error own own_outputs = Some outputs ->
  le!_block_count = Some count -> le!_outputs = Some outputs -> no_new_permission m0 m ->
  within own (own_count, most_blocks) \/ bounded_outputs own_outputs own m0 ->
  within values (count_at, most_blocks) \/ bounded_outputs outputs_at values m.
Proof.
  intros ge e le m arguments types values count_at outputs_at count outputs block_type own own_count own_outputs m0 evaluated
    count_argument count_type outputs_argument outputs_type own_count_is own_outputs_is count_is outputs_are fewer accepted.
  destruct accepted as [[value [value_is [few form]]] | [block [offset [value_is bounded]]]]; simpl in value_is.
  - left. rewrite own_count_is in value_is. injection value_is as value_is. subst value.
    destruct (argument_position _ _ _ _ _ _ _ _ _ evaluated count_argument) as [cast at_position].
    destruct (argument_at _ _ _ _ _ _ _ _ _ _ evaluated count_argument at_position) as [kind [value [kind_is [value_is cast_is]]]].
    rewrite count_type in kind_is. injection kind_is as kind_is. subst kind. apply long_cast in cast_is.
    apply temporary_value in value_is. exists count. split; [simpl; congruence | auto].
  - right. rewrite own_outputs_is in value_is. injection value_is as value_is. subst outputs.
    destruct (argument_position _ _ _ _ _ _ _ _ _ evaluated outputs_argument) as [cast at_position].
    destruct (argument_at _ _ _ _ _ _ _ _ _ _ evaluated outputs_argument at_position) as [kind [value [kind_is [value_is cast_is]]]].
    rewrite outputs_type in kind_is. injection kind_is as kind_is. subst kind. apply pointer_cast in cast_is.
    apply temporary_value in value_is. exists block, offset. split; [congruence | eapply bounded_after; eassumption].
Qed.

Lemma hash_blocks_of_ends : forall ge, holds_the_library ge ->
  Forall (is_known_to_end ge) [(_shrincs_hash_lanes_from_state, [])] ->
  function_ends ge (Internal f_shrincs_hash_lanes_from_state) anything writes_its_first_digest ->
  function_ends ge (Internal f_shrincs_hash_blocks_of)
    (fun arguments m => within arguments (2%nat, most_blocks) \/ bounded_outputs 3 arguments m) anything.
Proof.
  intros ge library known_ends lanes_end. apply function_body_ends. intros arguments m e le m' accepted entry fewer declared back.
  inversion entry as [_ _ _ _ bound].
  destruct arguments as [| hashes [| blocks [| count [| outputs [| secrecy [| extra others]]]]]]; try discriminate bound.
  injection bound as le_is. assert (count_is : le!_block_count = Some count) by (subst le; reflexivity).
  assert (outputs_are : le!_outputs = Some outputs) by (subst le; reflexivity). clear le_is entry.
  eapply named_call_ends with (2 := hash_from_state_ends ge library known_ends lanes_end) (3 := declared);
    [apply (its_functions _ library); vm_compute; reflexivity | reflexivity |].
  intros values evaluated. split; [| intros answer last fewer_last _; split; [exact fewer_last | exact I]].
  eapply (handed_on _ _ _ _ _ _ _ 3 4 _ _ _ _ 2 3); try exact evaluated; try exact accepted; try eassumption; reflexivity.
Qed.

Lemma hash_blocks_ends : forall ge, holds_the_library ge ->
  Forall (is_known_to_end ge) [(_shrincs_hash_lanes_from_state, [])] ->
  function_ends ge (Internal f_shrincs_hash_lanes_from_state) anything writes_its_first_digest ->
  function_ends ge (Internal f_shrincs_hash_blocks) (fun arguments _ => Forall (within arguments) [(2%nat, most_blocks)]) anything.
Proof.
  intros ge library known_ends lanes_end. apply function_body_ends. intros arguments m e le m' accepted entry fewer declared back.
  inversion entry as [_ _ _ _ bound].
  destruct arguments as [| hashes [| blocks [| count [| outputs [| extra others]]]]]; try discriminate bound.
  injection bound as le_is. assert (count_is : le!_block_count = Some count) by (subst le; reflexivity).
  assert (outputs_are : le!_outputs = Some outputs) by (subst le; reflexivity). clear le_is entry.
  inversion accepted as [| limit limits few _]. subst.
  eapply named_call_ends with (2 := hash_blocks_of_ends ge library known_ends lanes_end) (3 := declared);
    [apply (its_functions _ library); vm_compute; reflexivity | reflexivity |].
  intros values evaluated. split; [| intros answer last fewer_last _; split; [exact fewer_last | exact I]].
  eapply (handed_on _ _ _ _ _ _ _ 2 3 _ _ _ _ 2 3); try exact evaluated; try exact (or_introl few); try eassumption; reflexivity.
Qed.

(* ---- shrincs_sorted_step and shrincs_walk_chains ---- *)

(* An array in a structure is in the block of memory of the structure. *)
Lemma array_of_structure : forall ge e le m id kind structure attributes field element size value,
  eval_expr ge e le m (Efield (Ederef (Etempvar id kind) (Tstruct structure attributes)) field (tarray element size)) value ->
  exists block start offset, le!id = Some (Vptr block start) /\ value = Vptr block offset.
Proof.
  intros ge e le m id kind structure attributes field element size value evaluated.
  apply structure_or_array_value in evaluated; [| left; reflexivity | exact I].
  destruct evaluated as [block [offset [bits [value_is place]]]]. subst value.
  assert (inner : exists start, eval_expr ge e le m (Ederef (Etempvar id kind) (Tstruct structure attributes)) (Vptr block start))
    by (inversion place; subst; eauto).
  destruct inner as [start inner]. apply structure_or_array_value in inner; [| right; reflexivity | exact I].
  destruct inner as [same_block [same_start [same_bits [same inner]]]]. injection same as block_is start_is. subst same_block same_start.
  exists block, start, offset. split; [| reflexivity]. inversion inner. eapply temporary_value. eassumption.
Qed.

Lemma sorted_step_ends : forall ge, holds_the_library ge ->
  Forall (is_known_to_end ge) [(_shrincs_hash_lanes_from_state, [])] -> Forall (is_known_to_end ge) [(_shrincs_set_chain_step, [])] ->
  function_ends ge (Internal f_shrincs_hash_lanes_from_state) anything writes_its_first_digest ->
  function_ends ge (Internal f_shrincs_sorted_step) (bounded_outputs 0) anything.
Proof.
  intros ge library lanes_known step_known lanes_end. apply function_body_ends.
  intros arguments m e le m' [block [start [sorted_is bounded]]] entry fewer declared back.
  inversion entry as [_ _ _ _ bound].
  destruct arguments as [| sorted [| hashes [| count [| step [| extra others]]]]]; try discriminate bound.
  injection sorted_is as sorted_is. subst sorted.
  injection bound as le_is. assert (sorted_is : le!_sorted = Some (Vptr block start)) by (subst le; reflexivity). clear le_is entry.
  eapply checked_then; [exact (its_memsets _ library) | exact step_known | exact declared | vm_compute; reflexivity | | simpl; auto | simpl; auto].
  intros le1 m1 first. eapply quiet_more with (more := [_t'3; _walking_count]) in first; [| included].
  apply sequence_ends, sequence_ends, set_ends. intros secrecy _. simpl falls.
  eapply named_call_ends with (2 := hash_blocks_of_ends ge library lanes_known lanes_end) (3 := declared);
    [apply (its_functions _ library); vm_compute; reflexivity | reflexivity |].
  intros values evaluated. split.
  - right. destruct (argument_position _ _ _ _ _ _ _ 3 _ evaluated eq_refl) as [cast at_position].
    destruct (argument_at _ _ _ _ _ _ _ 3 _ _ evaluated eq_refl at_position) as [kind [value [kind_is [value_is cast_is]]]].
    injection kind_is as kind_is. subst kind. apply array_of_structure in value_is.
    destruct value_is as [other [other_start [offset [other_is value_is]]]]. subst value.
    rewrite PTree.gso, (proj1 first), sorted_is in other_is by (simpl; intuition discriminate).
    injection other_is as block_is _. subst other. injection cast_is as cast_is. subst cast.
    exists block, offset. split; [exact at_position |]. eapply bounded_after; [exact (permissions_chain _ _ _ fewer (proj2 first)) | exact bounded].
  - intros answer m2 fewer2 _. simpl falls.
    eapply checked_last; [exact (its_memsets _ library) | exact step_known | exact declared | vm_compute; reflexivity |].
    intros last fewer_last. split; [| exact I].
    exact (permissions_chain _ _ _ (proj2 first) (permissions_chain _ _ _ fewer2 fewer_last)).
Qed.

Lemma sorted_chains_have_an_end : forall ge, holds_the_library ge ->
  sizeof ge (Tstruct _shrincs_sorted_chains noattr) < largest_array.
Proof.
  intros ge library.
  assert (size : option_map (fun definition => co_sizeof definition <? largest_array) ((prog_comp_env prog)!_shrincs_sorted_chains)
    = Some true) by (vm_compute; reflexivity).
  destruct ((prog_comp_env prog)!_shrincs_sorted_chains) as [definition |] eqn:in_library; [| discriminate size].
  simpl sizeof. rewrite (its_types _ library _ _ in_library). simpl in size. injection size as size. apply Z.ltb_lt. exact size.
Qed.

(* A local variable is in a block made for it, as long as it is. *)
Lemma new_variable_is_bounded : forall m size m' block,
  Mem.alloc m 0 size = (m', block) -> size < largest_array -> bounded_block block m'.
Proof.
  intros m size m' block allocated has_end. split; [eapply Mem.valid_new_block; exact allocated |].
  intros offset permitted. eapply Mem.perm_alloc_3 in permitted; [| exact allocated]. lia.
Qed.

Lemma walk_chains_ends : forall ge, holds_the_library ge ->
  Forall (is_known_to_end ge) [(_shrincs_hash_lanes_from_state, [])] -> Forall (is_known_to_end ge) [(_shrincs_set_chain_step, [])] ->
  Forall (is_known_to_end ge) [(_shrincs_sort_longest_walks_first, []); (_shrincs_count_walking_chains, []);
    (_shrincs_chain_value, []); (_shrincs_wipe_bytes, [])] ->
  function_ends ge (Internal f_shrincs_hash_lanes_from_state) anything writes_its_first_digest ->
  function_ends ge (Internal f_shrincs_walk_chains) anything anything.
Proof.
  intros ge library lanes_known step_known known_ends lanes_end. apply function_body_ends.
  intros arguments m e le m' _ entry fewer declared back.
  inversion entry as [_ _ _ allocated _]. clear entry.
  assert (sorted_there : exists block, e!_sorted = Some (block, Tstruct _shrincs_sorted_chains noattr) /\ bounded_block block m').
  { inversion allocated as [| ? ? ? ? ? m1 block ? ? first_made others_made]. subst.
    inversion others_made as [| ? ? ? ? ? m2 counts ? ? second_made no_more]. subst. inversion no_more. subst.
    exists block. split; [reflexivity |]. eapply bounded_after; [eapply alloc_gives_no_permission; exact second_made |].
    eapply new_variable_is_bounded; [exact first_made | exact (sorted_chains_have_an_end ge library)]. }
  destruct sorted_there as [block [sorted_is bounded]]. clear allocated.
  do 2 (eapply checked_then; [exact (its_memsets _ library) | exact known_ends | exact declared | vm_compute; reflexivity | |
    simpl; auto | simpl; auto]; let le_before := fresh "le_before" in let m_before := fresh "m_before" in
    intros le_before m_before [_ ?]).
  apply sequence_ends, sequence_ends, set_ends. intros zero _. simpl falls.
  match goal with |- statement_ends _ _ _ ?now ?memory _ =>
    assert (so_far : no_new_permission m' memory) by eauto using permissions_chain;
    remember now as le0; remember memory as m0 end.
  eapply weaker_ways_out with (strong := quiet_ways [_relative_step; _t'5] false le0 m0).
  - eapply counting_loop_ends; [vm_compute; reflexivity | included | | apply quiet_from_start].
    intros le1 m1 before. apply sequence_ends, set_ends. intros count _. simpl falls.
    eapply named_call_ends with (2 := sorted_step_ends ge library lanes_known step_known lanes_end) (3 := declared);
      [apply (its_functions _ library); vm_compute; reflexivity | reflexivity |].
    intros values evaluated. split.
    + destruct (argument_position _ _ _ _ _ _ _ 0 _ evaluated eq_refl) as [cast at_position].
      destruct (argument_at _ _ _ _ _ _ _ 0 _ _ evaluated eq_refl at_position) as [kind [value [kind_is [value_is cast_is]]]].
      injection kind_is as kind_is. subst kind. apply pointer_cast in cast_is. subst cast.
      assert (value = Vptr block Ptrofs.zero).
      { inversion value_is as [| | | | | place kind other offset located | | | | | | place other offset bits read located]; subst;
          [| inversion located]. inversion located; subst; congruence. }
      subst value. exists block, Ptrofs.zero. split; [exact at_position |].
      exact (bounded_after _ _ _ (permissions_chain _ _ _ so_far (proj2 before)) bounded).
    + intros answer m2 fewer2 _. split; [| exact fewer2].
      intros id other. simpl. apply PTree.gso. intros is_count. subst id. apply other. simpl. auto.
  - simpl. intros le1 m1 [_ fewer1].
    eapply checked_last; [exact (its_memsets _ library) | exact known_ends | exact declared | vm_compute; reflexivity |].
    intros last fewer_last. split; [| exact I]. exact (permissions_chain _ _ _ so_far (permissions_chain _ _ _ fewer1 fewer_last)).
  - simpl. auto.
  - simpl. auto.
  - simpl. intros last [never _]. discriminate never.
Qed.
