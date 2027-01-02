(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The functions of src/engine.h that hash several blocks: their loops end, each for a reason of its own. *)

From Stdlib Require Import List Lia ZArith Bool.
From compcert Require Import Coqlib Maps Integers Values AST Memory Globalenvs Ctypes Cop Clight Clightdefs.
From ShrincsC Require Import library.
From ShrincsProofsC Require Import Ends EndsRules EndsChecker EndsBounds.
Import ListNotations.
Local Open Scope Z_scope.

Ltac declared_nothing := intros id present; exfalso; apply present; apply PTree.gempty.
Ltac included := let id := fresh in let present := fresh in intros id present; simpl in present |- *; tauto.

(* A statement that the checker accepts, in the middle of a proof made by hand. *)
Ltac checked known_ends := eapply always_ends_is_right; [| exact known_ends | eassumption | vm_compute; reflexivity].

(* ---- shrincs_truncated_digest ---- *)

(* `output[4u * word]`, the first byte that a turn writes. *)
Definition first_byte_of_word : expr :=
  Ederef (Ebinop Oadd (Etempvar _output (tptr tuchar))
    (Ebinop Omul (Econst_int (Int.repr 4) tuint) (Etempvar _word tulong) tulong) (tptr tuchar)) tuchar.

Lemma first_byte_at_zero : forall ge e le m block offset bits,
  is_zero _word le -> eval_lvalue ge e le m first_byte_of_word block offset bits -> le!_output = Some (Vptr block offset).
Proof.
  intros ge e le m block offset bits [word [word_is zero]] place.
  inversion place as [| | inner kind start_block start pointed | |]; subst.
  destruct (binary_value _ _ _ _ _ _ _ _ _ pointed) as [pointer [index [pointer_is [index_is added]]]].
  destruct (add_to_pointer _ _ _ _ _ _ _ _ added) as [start [n [pointer_shape [index_shape offset_is]]]].
  destruct (binary_value _ _ _ _ _ _ _ _ _ index_is) as [four [factor [four_is [factor_is product]]]].
  apply constant_value in four_is. apply temporary_value in factor_is, pointer_is.
  subst pointer four index. assert (factor = word) by congruence. subst factor.
  destruct word as [| | counted | | |]; try discriminate product.
  apply number_zero in zero; [| eauto]. injection zero as zero. subst counted. injection product as product.
  assert (n = Int64.zero) by (rewrite <- product; reflexivity). subst n.
  rewrite add_nothing in offset_is. subst offset. exact pointer_is.
Qed.

Lemma truncated_digest_ends : forall ge,
  holds_the_library ge ->
  function_ends ge (Internal f_shrincs_truncated_digest) anything
    (fun arguments m => exists output, nth_error arguments 0 = Some output /\ touched output m).
Proof.
  intros ge library. apply function_body_ends. intros arguments m e le m' _ entry fewer declared back.
  inversion entry as [_ _ _ _ bound].
  destruct arguments as [| output [| state [| extra others]]]; try discriminate bound.
  injection bound as le_is. assert (output_is : le!_output = Some output) by (subst le; reflexivity). clear le_is entry.
  eapply sequence_ends, set_ends. intros zero zero_is. apply zero_as_long in zero_is. subst zero.
  eapply weaker_ways_out with (strong := and_shows (touched output m')
    (quiet_ways [_word; _value] false (PTree.set _word (Vlong Int64.zero) le) m')).
  - eapply counting_loop_shows with (counter := _word) (kind := tulong); [reflexivity | reflexivity | included | | | |].
    + intros le1 m1 _ zero stopped. exfalso. apply stops_from_zero in stopped; [| right; reflexivity | exact zero].
      destruct stopped as [limit [limit_is none]].
      destruct (binary_value _ _ _ _ _ _ _ _ _ limit_is) as [bytes [word_bytes [bytes_is [word_bytes_is divided]]]].
      apply constant_value in bytes_is, word_bytes_is. subst bytes word_bytes.
      injection divided as divided. subst limit. discriminate none.
    + intros le1 m1 before. apply sequence_ends, set_ends. intros value _. apply sequence_ends, assign_ends.
      intros block offset bits value' stored m2 place _ _ assigned.
      assert (fewer_now : no_new_permission m1 m2) by (eapply assign_gives_no_permission; exact assigned).
      assert (shows : is_zero _word le1 -> touched output m').
      { intros [word [word_is zero]]. apply (touched_before _ _ _ (proj2 before)). exists block, offset.
        split; [| intros _; eapply written_byte_is_there; exact assigned].
        apply first_byte_at_zero in place.
        - rewrite PTree.gso, (proj1 before), PTree.gso in place by (simpl; intuition discriminate). congruence.
        - exists word. rewrite PTree.gso by discriminate. auto. }
      assert (silent : forall le' last, quiet [] (PTree.set _value value le1) m2 le' last ->
        quiet [_value] le1 m1 le' last).
      { intros le' last [same fewer_last]. split; [| eapply permissions_chain; eassumption].
        intros id other. rewrite same by (simpl; tauto). apply PTree.gso. simpl in other. intuition congruence. }
      eapply weaker_ways_out with (strong := quiet_ways [] false (PTree.set _value value le1) m2); simpl.
      * checked (Forall_nil (is_known_to_end ge)). exact (its_memsets _ library).
      * auto.
      * auto.
      * auto.
      * intros last [never _]. discriminate never.
    + apply quiet_from_start.
    + left. exists (Vlong Int64.zero). split; [apply PTree.gss | reflexivity].
  - simpl. intros le1 last [[_ fewer_last] shown]. split; [exact fewer_last |]. exists output. split; [reflexivity |].
    eapply touched_before; eassumption.
  - simpl. auto.
  - simpl. auto.
  - simpl. intros last [[never _] _]. discriminate never.
Qed.

(* ---- shrincs_hash_lanes_from_state ---- *)

(* `outputs[lane]`, where a lane leaves its digest. *)
Definition output_of_lane : expr :=
  Efield (Ederef (Ebinop Oadd (Etempvar _outputs (tptr (Tstruct _shrincs_hash_value noattr))) (Etempvar _lane__1 tulong)
    (tptr (Tstruct _shrincs_hash_value noattr))) (Tstruct _shrincs_hash_value noattr)) _bytes (tarray tuchar 16).

(* The bytes of a hash are at the start of the structure that holds them. *)
Lemma bytes_of_a_hash_are_first : forall ge definition delta bits, holds_the_library ge ->
  (genv_cenv ge)!_shrincs_hash_value = Some definition ->
  field_offset ge _bytes (co_members definition) = Errors.OK (delta, bits) -> delta = 0 /\ bits = Full.
Proof.
  intros ge definition delta bits library defined place.
  assert (members : option_map co_members ((prog_comp_env prog)!_shrincs_hash_value) = Some [Member_plain _bytes (tarray tuchar 16)])
    by (vm_compute; reflexivity).
  destruct ((prog_comp_env prog)!_shrincs_hash_value) as [written_one |] eqn:in_library; [| discriminate members].
  pose proof (its_types _ library _ _ in_library) as same. rewrite defined in same. injection same as same. subst written_one.
  simpl in members. injection members as members. rewrite members in place. cbv in place.
  injection place as delta_is bits_is. auto.
Qed.

Lemma structure_or_array_value : forall ge e le m place value,
  access_mode (typeof place) = By_reference \/ access_mode (typeof place) = By_copy ->
  match place with Evar _ _ | Ederef _ _ | Efield _ _ _ => True | _ => False end ->
  eval_expr ge e le m place value -> exists block offset bits, value = Vptr block offset /\ eval_lvalue ge e le m place block offset bits.
Proof.
  intros ge e le m place value mode is_place evaluated.
  destruct evaluated as [| | | | | | | | | | | place block offset bits value located read]; try contradiction is_place.
  destruct read as [chunk loaded by_value | | | size sign start width value loaded];
    [destruct mode; congruence | eauto 6 | eauto 6 |].
  exfalso. inversion loaded as [? ? ? ? ? ? ? ? ? ? ? ? ? ? type_is]. rewrite <- type_is in mode.
  assert (number_by_value : forall size sign attributes, access_mode (Tint size sign attributes) <> By_reference /\
    access_mode (Tint size sign attributes) <> By_copy) by (intros [] [] ?; split; discriminate).
  destruct mode as [mode | mode]; [eapply (proj1 (number_by_value _ _ _)) | eapply (proj2 (number_by_value _ _ _))]; exact mode.
Qed.

Lemma output_of_lane_at_zero : forall ge e le m value, holds_the_library ge ->
  is_zero _lane__1 le -> eval_expr ge e le m output_of_lane value -> le!_outputs = Some value.
Proof.
  intros ge e le m value library [lane [lane_is zero]] evaluated.
  apply structure_or_array_value in evaluated; [| left; reflexivity | exact I].
  destruct evaluated as [block [offset [bits [value_is place]]]]. subst value.
  inversion place as [| | | inner field kind start_block start id definition attributes delta field_bits inner_is type_is defined field_is |]; subst;
    [| discriminate].
  simpl in type_is. injection type_is as id_is _. subst id.
  destruct (bytes_of_a_hash_are_first _ _ _ _ library defined field_is) as [delta_is _]. subst delta.
  change (Ptrofs.repr 0) with Ptrofs.zero. rewrite Ptrofs.add_zero. clear place defined field_is.
  apply structure_or_array_value in inner_is; [| right; reflexivity | exact I].
  destruct inner_is as [block' [offset' [bits' [same place]]]]. injection same as same_block same_offset. subst block' offset'.
  inversion place as [| | inner kind block' offset' pointed | |]; subst.
  destruct (binary_value _ _ _ _ _ _ _ _ _ pointed) as [pointer [index [pointer_is [index_is added]]]].
  destruct (add_to_pointer _ _ _ _ _ _ _ _ added) as [first [n [pointer_shape [index_shape offset_is]]]].
  apply temporary_value in pointer_is, index_is. subst pointer index.
  assert (same : Some (Vlong n) = Some lane) by congruence. injection same as same. subst lane.
  apply number_zero in zero; [| eauto]. injection zero as zero. subst n.
  rewrite add_nothing in offset_is. rewrite offset_is. exact pointer_is.
Qed.

(* A run with one lane or more has written its first digest at the place it was given. *)
Definition writes_its_first_digest (arguments : list val) (m : mem) : Prop :=
  exists lanes outputs, nth_error arguments 3 = Some lanes /\ nth_error arguments 4 = Some outputs /\
    (number lanes = 0 \/ touched outputs m).

Lemma hash_lanes_from_state_ends : forall ge, holds_the_library ge ->
  Forall (is_known_to_end ge) [(_shrincs_copy_state, []); (_shrincs_compress_lanes, []); (_shrincs_wipe_bytes, [])] ->
  function_ends ge (Internal f_shrincs_hash_lanes_from_state) anything writes_its_first_digest.
Proof.
  intros ge library known_ends. apply function_body_ends. intros arguments m e le m' _ entry fewer declared back.
  inversion entry as [_ _ _ _ bound].
  destruct arguments as [| hashing [| start [| blocks [| lanes [| outputs [| secrecy [| extra others]]]]]]];
    try discriminate bound.
  injection bound as le_is. assert (lanes_are : le!_lane_count = Some lanes) by (subst le; reflexivity).
  assert (outputs_are : le!_outputs = Some outputs) by (subst le; reflexivity). clear le_is entry.
  eapply checked_then; [exact (its_memsets _ library) | exact known_ends | exact declared | vm_compute; reflexivity | | simpl; auto | simpl; auto].
  intros le1 m1 first_loop.
  eapply checked_then; [exact (its_memsets _ library) | exact known_ends | exact declared | vm_compute; reflexivity | | simpl; auto | simpl; auto].
  intros le2 m2 compressed.
  apply sequence_ends, sequence_ends, set_ends. intros zero zero_is. apply zero_as_long in zero_is. subst zero.
  assert (so_far : quiet [_lane; _lane__1] le m' (PTree.set _lane__1 (Vlong Int64.zero) le2) m2).
  { eapply quiet_chain; [eapply quiet_more; [exact first_loop | included] |].
    eapply quiet_chain; [eapply quiet_more; [exact compressed | included] |].
    eapply quiet_more; [exact (quiet_result (Some _lane__1) _ _ _ _ (permissions_kept m2)) | included]. }
  assert (unchanged : forall le3 m3 id, quiet [_lane__1] (PTree.set _lane__1 (Vlong Int64.zero) le2) m2 le3 m3 ->
    ~ In id [_lane; _lane__1] -> le3!id = le!id).
  { intros le3 m3 id turns. eapply quiet_more with (more := [_lane; _lane__1]) in turns; [| included].
    exact (proj1 (quiet_chain _ _ _ _ _ _ _ so_far turns) id). }
  pose proof (proj2 so_far) as fewer2.
  eapply weaker_ways_out with (strong := and_shows (number lanes = 0 \/ touched outputs m2)
    (quiet_ways [_lane__1] false (PTree.set _lane__1 (Vlong Int64.zero) le2) m2)).
  - eapply counting_loop_shows with (counter := _lane__1) (kind := tulong); [reflexivity | reflexivity | included | | | |].
    + intros le3 m3 before zero stopped. left. apply stops_from_zero in stopped; [| left; reflexivity | exact zero].
      destruct stopped as [limit [limit_is none]]. apply temporary_value in limit_is.
      rewrite (unchanged _ _ _ before) in limit_is by (simpl; intuition discriminate). congruence.
    + intros le3 m3 before. eapply named_call_ends with (2 := truncated_digest_ends ge library) (3 := declared);
        [apply (its_functions _ library); vm_compute; reflexivity | reflexivity |].
      intros values evaluated. split; [exact I |]. intros answer m4 fewer4 [output [output_is there]].
      split; [apply (quiet_result None); exact fewer4 |]. intros zero. right.
      apply (touched_before _ _ _ (proj2 before)).
      destruct (argument_at _ _ _ _ _ _ _ 0 output_of_lane _ evaluated eq_refl output_is) as [kind [value [kind_is [value_is cast_is]]]].
      injection kind_is as kind_is. subst kind. apply (output_of_lane_at_zero _ _ _ _ _ library zero) in value_is.
      rewrite (unchanged _ _ _ before) in value_is by (simpl; intuition discriminate).
      assert (value = outputs) by congruence. subst value.
      destruct there as [block [offset [output_shape there]]]. subst output.
      destruct outputs; try discriminate cast_is. injection cast_is as same_block same_offset. subst. exists block, offset. auto.
    + apply quiet_from_start.
    + left. exists (Vlong Int64.zero). split; [apply PTree.gss | reflexivity].
  - simpl. intros le3 m3 [[_ fewer3] shown].
    eapply checked_last; [exact (its_memsets _ library) | exact known_ends | exact declared | vm_compute; reflexivity |].
    intros last fewer_last. split; [exact (permissions_chain _ _ _ fewer2 (permissions_chain _ _ _ fewer3 fewer_last)) |].
    exists lanes, outputs. split; [reflexivity |]. split; [reflexivity |].
    destruct shown as [none | there]; [left; exact none | right].
    exact (touched_before _ _ _ (permissions_chain _ _ _ fewer fewer2) there).
  - simpl. auto.
  - simpl. auto.
  - simpl. intros last [[never _] _]. discriminate never.
Qed.

(* ---- shrincs_hash_from_state ---- *)

(* What a caller must give: few blocks, or a place for the digests that is in a block of memory with an end. *)
Definition most_blocks : Z := 2 ^ 32.
Definition few_blocks (arguments : list val) : Prop := within arguments (3%nat, most_blocks).
Definition bounded_outputs (position : nat) (arguments : list val) (m : mem) : Prop :=
  exists block offset, nth_error arguments position = Some (Vptr block offset) /\ bounded_block block m.

(* What is left to hash, in blocks or in bytes, when `done` blocks are. *)
Definition left_to_hash (count outputs : val) (m : mem) (done left : Z) : Prop :=
  number count <= most_blocks /\ done <= most_blocks /\ left = most_blocks - done \/
  exists block offset, outputs = Vptr block offset /\ bounded_block block m /\
    (done = 0 \/ Ptrofs.unsigned offset + 16 * done < largest_array + 64) /\ left = largest_array + 64 - 16 * done.

Lemma size_of_a_hash : forall ge, holds_the_library ge -> sizeof ge (Tstruct _shrincs_hash_value noattr) = 16.
Proof.
  intros ge library.
  assert (size : option_map co_sizeof ((prog_comp_env prog)!_shrincs_hash_value) = Some 16) by (vm_compute; reflexivity).
  destruct ((prog_comp_env prog)!_shrincs_hash_value) as [definition |] eqn:in_library; [| discriminate size].
  simpl sizeof. rewrite (its_types _ library _ _ in_library). simpl in size. injection size as size. exact size.
Qed.

(* One more group of four: there is less left, and `done` has not started again from zero. *)
Lemma four_more : forall ge count outputs m done left m1 output,
  holds_the_library ge -> left_to_hash count outputs m (Int64.unsigned done) left -> no_new_permission m m1 ->
  Int64.unsigned (Int64.add done (Int64.repr 4)) <= number count ->
  sem_binary_operation ge Oadd outputs (tptr (Tstruct _shrincs_hash_value noattr)) (Vlong done) tulong m1 = Some output ->
  touched output m1 ->
  exists lower, 0 <= lower < left /\ left_to_hash count outputs m (Int64.unsigned (Int64.add done (Int64.repr 4))) lower.
Proof.
  intros ge count outputs m done left m1 output library known fewer below added there.
  pose proof (Int64.unsigned_range done) as done_range. change Int64.modulus with 18446744073709551616 in done_range.
  assert (no_wrap : Int64.unsigned done < 2 ^ 33 -> Int64.unsigned (Int64.add done (Int64.repr 4)) = Int64.unsigned done + 4).
  { intros small. change (2 ^ 33) with 8589934592 in small. unfold Int64.add. change (Int64.unsigned (Int64.repr 4)) with 4.
    apply Int64.unsigned_repr. change Int64.max_unsigned with 18446744073709551615. lia. }
  unfold left_to_hash, most_blocks, largest_array in *. change (2 ^ 32) with 4294967296 in *. change (2 ^ 33) with 8589934592 in *.
  destruct known as [[few [done_few left_is]] | [block [offset [outputs_are [bounded [so_far left_is]]]]]].
  - rewrite no_wrap in * by lia. eexists. split; [| left; split; [exact few | split; [lia | reflexivity]]]. lia.
  - subst outputs. destruct there as [other [place [output_is there]]]. subst output.
    destruct (add_to_pointer _ _ _ _ _ _ _ _ added) as [start [n [same [same_done place_is]]]].
    injection same as same_block same_offset. injection same_done as same_done. subst other start n.
    destruct (bounded_after _ _ _ fewer bounded) as [valid bounds]. specialize (bounds _ (there valid)).
    unfold largest_array in bounds. change (2 ^ 32) with 4294967296 in bounds. rewrite (size_of_a_hash ge library) in place_is.
    pose proof (Ptrofs.unsigned_range offset) as offset_range.
    assert (place_number : Ptrofs.unsigned place = Ptrofs.unsigned offset + 16 * Int64.unsigned done).
    { assert (small : Int64.unsigned done < 8589934592) by lia.
      assert (product : Ptrofs.unsigned (Ptrofs.mul (Ptrofs.repr 16) (Ptrofs.of_int64 done)) = 16 * Int64.unsigned done).
      { unfold Ptrofs.mul, Ptrofs.of_int64. change (Ptrofs.unsigned (Ptrofs.repr 16)) with 16.
        rewrite (Ptrofs.unsigned_repr (Int64.unsigned done)) by (change Ptrofs.max_unsigned with 18446744073709551615; lia).
        apply Ptrofs.unsigned_repr. change Ptrofs.max_unsigned with 18446744073709551615. lia. }
      rewrite place_is. unfold Ptrofs.add. rewrite product. apply Ptrofs.unsigned_repr.
      change Ptrofs.max_unsigned with 18446744073709551615. change Ptrofs.modulus with 18446744073709551616 in offset_range.
      destruct so_far as [zero | so_far]; [rewrite zero; lia | lia]. }
    rewrite no_wrap in * by lia. eexists. split.
    2: { right. exists block, offset. split; [reflexivity |]. split; [exact bounded |]. split; [right; lia | reflexivity]. }
    lia.
Qed.

Lemma hash_from_state_ends : forall ge, holds_the_library ge ->
  Forall (is_known_to_end ge) [(_shrincs_hash_lanes_from_state, [])] ->
  function_ends ge (Internal f_shrincs_hash_lanes_from_state) anything writes_its_first_digest ->
  function_ends ge (Internal f_shrincs_hash_from_state)
    (fun arguments m => few_blocks arguments \/ bounded_outputs 4 arguments m) anything.
Proof.
  intros ge library known_ends lanes_end. apply function_body_ends. intros arguments m e le m' accepted entry fewer declared back.
  inversion entry as [_ _ _ _ bound].
  destruct arguments as [| hashing [| start [| blocks [| count [| outputs [| secrecy [| extra others]]]]]]];
    try discriminate bound.
  injection bound as le_is. assert (count_is : le!_block_count = Some count) by (subst le; reflexivity).
  assert (outputs_are : le!_outputs = Some outputs) by (subst le; reflexivity). clear le_is entry.
  apply sequence_ends, set_ends. intros zero zero_is. apply zero_as_long in zero_is. subst zero.
  assert (at_start : exists left, left_to_hash count outputs m' (Int64.unsigned Int64.zero) left).
  { destruct accepted as [[value [value_is [few _]]] | [block [offset [value_is bounded]]]];
      injection value_is as value_is; subst.
    - eexists. left. split; [exact few |]. split; [discriminate | reflexivity].
    - eexists. right. exists block, offset. split; [reflexivity |]. split; [eapply bounded_after; eassumption |].
      split; [left; reflexivity | reflexivity]. }
  destruct at_start as [all_left at_start].
  set (le0 := PTree.set _done (Vlong Int64.zero) le).
  apply sequence_ends. apply loop_ends with (left := all_left)
    (known := fun left le1 m1 => quiet [_done] le0 m' le1 m1 /\
      exists done, le1!_done = Some (Vlong done) /\ left_to_hash count outputs m' (Int64.unsigned done) left).
  2: { split; [apply quiet_from_start |]. exists Int64.zero. split; [apply PTree.gss | exact at_start]. }
  clear all_left at_start. intros left le1 m1 [so_far [done [done_is known]]] after_body.
  assert (unchanged : forall id, id <> _done -> le1!id = le!id).
  { intros id other. rewrite (proj1 so_far) by (simpl; intuition congruence). apply PTree.gso. exact other. }
  apply sequence_ends, if_ends. intros value is_true evaluated says. destruct is_true.
  - apply skip_ends. simpl falls.
    destruct (binary_value _ _ _ _ _ _ _ _ _ evaluated) as [next [limit [next_is [limit_is compared]]]].
    destruct (binary_value _ _ _ _ _ _ _ _ _ next_is) as [current [four [current_is [four_is added]]]].
    apply temporary_value in current_is, limit_is. apply constant_value in four_is. subst four.
    rewrite done_is in current_is. injection current_is as current_is. subst current.
    rewrite unchanged, count_is in limit_is by discriminate. injection limit_is as limit_is. subst limit.
    destruct (add_to_long _ _ _ _ _ added) as [same [same_is next_shape]]. injection same_is as same_is. subst same next.
    destruct (compared_longs _ _ _ _ _ _ (or_intror eq_refl) compared says) as [low [high [low_is [count_shape [below _]]]]].
    injection low_is as low_is. subst low count. change (Int64.repr (Int.unsigned (Int.repr 4))) with (Int64.repr 4) in below.
    eapply named_call_ends with (2 := lanes_end) (3 := declared);
      [apply (its_functions _ library); vm_compute; reflexivity | reflexivity |].
    intros values values_are. split; [exact I |]. intros answer m2 fewer2 [lanes [output [lanes_are [output_is wrote]]]].
    simpl falls. unfold after_body. apply set_ends. intros sum sum_is.
    destruct (binary_value _ _ _ _ _ _ _ _ _ sum_is) as [current [four [current_is [four_is added_again]]]].
    apply temporary_value in current_is. apply constant_value in four_is. subst four. simpl in current_is.
    rewrite done_is in current_is. injection current_is as current_is. subst current.
    destruct (add_to_long _ _ _ _ _ added_again) as [same [same_is sum_shape]]. injection same_is as same_is. subst same sum.
    change (Int64.repr (Int.unsigned (Int.repr 4))) with (Int64.repr 4).
    destruct (argument_at _ _ _ _ _ _ _ 3 _ _ values_are eq_refl lanes_are) as [kind [value' [kind_is [value_is cast_is]]]].
    injection kind_is as kind_is. subst kind. apply constant_value in value_is. subst value'.
    injection cast_is as cast_is. subst lanes. destruct wrote as [none | there]; [discriminate none |].
    destruct (argument_at _ _ _ _ _ _ _ 4 _ _ values_are eq_refl output_is) as [kind [value' [kind_is [value_is same]]]].
    injection kind_is as kind_is. subst kind. apply pointer_cast in same. subst value'.
    destruct (binary_value _ _ _ _ _ _ _ _ _ value_is) as [pointer [index [pointer_is [index_is pointed]]]].
    apply temporary_value in pointer_is, index_is. rewrite done_is in index_is. injection index_is as index_is. subst index.
    rewrite unchanged, outputs_are in pointer_is by discriminate. injection pointer_is as pointer_is. subst pointer.
    destruct (four_more _ _ _ _ _ _ _ _ library known (proj2 so_far) below pointed there) as [lower [less known_after]].
    exists lower. split; [exact less |]. split.
    + eapply quiet_chain; [exact so_far |]. exact (quiet_result (Some _done) _ _ _ _ fewer2).
    + eexists. split; [apply PTree.gss | exact known_after].
  - apply break_ends. simpl.
    eapply checked_last; [exact (its_memsets _ library) | exact known_ends | exact declared | vm_compute; reflexivity |].
    intros last fewer_last. split; [| exact I]. eapply permissions_chain; [exact (proj2 so_far) | exact fewer_last].
Qed.
