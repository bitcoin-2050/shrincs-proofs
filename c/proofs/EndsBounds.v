(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The functions of the library whose loops do not count one by one, and those that must be called with care.

   Three loops end because of what they are given. `shrincs_hash_from_state` counts four by four: with a count of blocks
   close to 2^64, `done + 4` would start again from zero and the loop would never stop. Most of its callers give a
   constant. `shrincs_sorted_step` gives a count read in memory: there the loop ends because each turn writes one more
   part of an array, and an array has an end. `shrincs_base_2b` counts bits eight by eight: its callers give constants. *)

From Stdlib Require Import List Lia ZArith Bool.
From compcert Require Import Coqlib Maps Integers Values AST Memory Globalenvs Ctypes Cop Clight Clightdefs.
From ShrincsC Require Import library.
From ShrincsProofsC Require Import Ends EndsRules EndsChecker.
Import ListNotations.
Local Open Scope Z_scope.

(* The functions of the library and the types of its structures, as `clightgen` writes them, in a program that may
   hold other ones. *)
Record holds_the_library (ge : genv) : Prop := {
  its_functions : has_functions_of prog ge;
  its_memsets : memsets_are_outside ge;
  its_types : forall id definition, (prog_comp_env prog)!id = Some definition -> (genv_cenv ge)!id = Some definition }.

(* ---- Calls by name, arguments and places ---- *)

Lemma named_call_ends : forall ge e id types answer_type convention arguments called accepts shows variables result le m out,
  names ge id called -> function_ends ge called accepts shows -> only_declared variables e -> names_declared variables id = false ->
  (forall values, eval_exprlist ge e le m arguments types values -> accepts values m /\
    forall answer m', no_new_permission m m' -> shows values m -> falls out (set_opttemp result answer le) m') ->
  statement_ends ge e (Scall result (Evar id (Tfunction types answer_type convention)) arguments) le m out.
Proof.
  intros ge e id types answer_type convention arguments called accepts shows variables result le m out named called_ends
    declared global use. apply names_declared_says in global. apply call_ends.
  intros types' answer_type' convention' pointer values found classified pointed evaluated is_found _.
  simpl in classified. injection classified as types_are _ _. subst types'.
  destruct (global_function_value _ _ _ _ _ _ _ _ _ _ _ declared global pointed is_found) as [block [symbol pointed_by]].
  destruct named as [block' [symbol' pointed_by']]. rewrite symbol' in symbol. injection symbol as same. subst block'.
  rewrite pointed_by' in pointed_by. injection pointed_by as same. subst found.
  destruct (use values evaluated) as [accepted fall]. eauto.
Qed.

Lemma argument_at : forall ge e le m arguments types values position argument cast,
  eval_exprlist ge e le m arguments types values -> nth_error arguments position = Some argument ->
  nth_error values position = Some cast ->
  exists kind value, nth_error types position = Some kind /\ eval_expr ge e le m argument value /\
    sem_cast value (typeof argument) kind m = Some cast.
Proof.
  intros ge e le m arguments types values position argument cast evaluated. revert position.
  induction evaluated as [| first others kind kinds value first_cast casts value_is cast_is _ hypothesis];
    intros [| position] argument_is at_position; try discriminate argument_is.
  - injection argument_is as same. injection at_position as same_cast. subst argument cast.
    exists kind, value. auto.
  - exact (hypothesis position argument_is at_position).
Qed.

Lemma argument_position : forall ge e le m arguments types values position argument,
  eval_exprlist ge e le m arguments types values -> nth_error arguments position = Some argument ->
  exists cast, nth_error values position = Some cast.
Proof.
  intros ge e le m arguments types values position argument evaluated. revert position.
  induction evaluated as [| first others kind kinds value first_cast casts value_is cast_is _ hypothesis];
    intros [| position] argument_is; try discriminate argument_is; [simpl; eauto | exact (hypothesis position argument_is)].
Qed.

(* A pointer stays itself when it is given to a parameter that is a pointer. *)
Lemma pointer_cast : forall value kind attributes parameter parameter_attributes m cast,
  sem_cast value (Tpointer kind attributes) (Tpointer parameter parameter_attributes) m = Some cast -> cast = value.
Proof. intros value kind attributes parameter parameter_attributes m cast cast_is. destruct value; try discriminate cast_is; injection cast_is; auto. Qed.

(* A pointer to a place that the memory holds, if the block was there. *)
Definition touched (pointer : val) (m : mem) : Prop :=
  exists block offset, pointer = Vptr block offset /\
    (Mem.valid_block m block -> Mem.perm m block (Ptrofs.unsigned offset) Max Nonempty).

Lemma touched_before : forall pointer m m', no_new_permission m m' -> touched pointer m' -> touched pointer m.
Proof.
  intros pointer m m' fewer [block [offset [pointer_is permitted]]]. exists block, offset. split; [exact pointer_is |].
  intros valid. destruct (fewer block valid) as [still back]. auto.
Qed.

(* No block is that large, and this one ends somewhere. *)
Definition largest_array : Z := 2 ^ 32.
Definition bounded_block (block : block) (m : mem) : Prop :=
  Mem.valid_block m block /\ forall offset, Mem.perm m block offset Max Nonempty -> 0 <= offset < largest_array.

Lemma bounded_after : forall block m m', no_new_permission m m' -> bounded_block block m -> bounded_block block m'.
Proof.
  intros block m m' fewer [valid bounds]. destruct (fewer block valid) as [still back]. split; [exact still |]. auto.
Qed.

Lemma add_to_long : forall ge (left : val) constant m sum,
  sem_binary_operation ge Oadd left tulong (Vint constant) tuint m = Some sum ->
  exists n, left = Vlong n /\ sum = Vlong (Int64.add n (Int64.repr (Int.unsigned constant))).
Proof. intros ge left constant m sum added. destruct left; try discriminate added. injection added as same. eauto. Qed.

Lemma add_to_word : forall ge (left : val) constant m sum,
  sem_binary_operation ge Oadd left tuint (Vint constant) tuint m = Some sum ->
  exists n, left = Vint n /\ sum = Vint (Int.add n constant).
Proof. intros ge left constant m sum added. destruct left; try discriminate added. injection added as same. eauto. Qed.

Lemma compared_longs : forall ge operator (left right : val) m answer,
  operator = Olt \/ operator = Ole ->
  sem_binary_operation ge operator left tulong right tulong m = Some answer -> bool_val answer tint m = Some true ->
  exists low high, left = Vlong low /\ right = Vlong high /\ Int64.unsigned low <= Int64.unsigned high /\
    (operator = Olt -> Int64.unsigned low < Int64.unsigned high).
Proof.
  intros ge operator left right m answer which compared holds.
  destruct left as [| | low | | | other offset]; try (destruct which; subst operator; destruct right; discriminate compared).
  destruct right as [| | high | | | other offset]; try (destruct which; subst operator; discriminate compared).
  exists low, high. split; [reflexivity |]. split; [reflexivity |].
  destruct which; subst operator.
  - assert (answer_is : Some answer = Some (Val.of_bool (Int64.ltu low high))) by (rewrite <- compared; reflexivity).
    injection answer_is as answer_is. rewrite answer_is in holds. unfold Int64.ltu in holds.
    destruct (zlt (Int64.unsigned low) (Int64.unsigned high)); [| discriminate holds]. split; [lia | auto].
  - assert (answer_is : Some answer = Some (Val.of_bool (negb (Int64.ltu high low)))) by (rewrite <- compared; reflexivity).
    injection answer_is as answer_is. rewrite answer_is in holds. unfold Int64.ltu in holds.
    destruct (zlt (Int64.unsigned high) (Int64.unsigned low)); [discriminate holds |]. split; [lia | discriminate].
Qed.

Lemma zero_as_long : forall ge e le m value,
  eval_expr ge e le m (Ecast (Econst_int (Int.repr 0) tint) tulong) value -> value = Vlong Int64.zero.
Proof.
  intros ge e le m value evaluated.
  inversion evaluated as [| | | | | | | | inner kind start cast start_is cast_is | | | place block offset bits read located]; subst;
    [| inversion located].
  apply constant_value in start_is. subst start. injection cast_is as same. subst value. reflexivity.
Qed.

(* Where a pointer goes when a number is added to it. *)
Lemma add_to_pointer : forall ge pointer kind attributes (index : val) m block offset,
  sem_binary_operation ge Oadd pointer (Tpointer kind attributes) index tulong m = Some (Vptr block offset) ->
  exists start n, pointer = Vptr block start /\ index = Vlong n /\
    offset = Ptrofs.add start (Ptrofs.mul (Ptrofs.repr (sizeof ge kind)) (Ptrofs.of_int64 n)).
Proof.
  intros ge pointer kind attributes index m block offset added.
  change (sem_add_ptr_long ge kind pointer index = Some (Vptr block offset)) in added. unfold sem_add_ptr_long in added.
  destruct pointer as [| | | | | start_block start]; destruct index as [| | n | | |]; try discriminate added.
  injection added as same_block same_offset. subst block offset. exists start, n. auto.
Qed.

Lemma add_nothing : forall offset size, Ptrofs.add offset (Ptrofs.mul (Ptrofs.repr size) (Ptrofs.of_int64 Int64.zero)) = offset.
Proof.
  intros offset size. change (Ptrofs.of_int64 Int64.zero) with Ptrofs.zero.
  rewrite Ptrofs.mul_zero. apply Ptrofs.add_zero.
Qed.

(* A byte is written only where the memory lets it. *)
Lemma written_byte_is_there : forall ce m block offset bits value m',
  assign_loc ce tuchar m block offset bits value m' -> Mem.perm m block (Ptrofs.unsigned offset) Max Nonempty.
Proof.
  intros ce m block offset bits value m' assigned. inversion assigned as [stored chunk last mode store | | ]; subst.
  - injection mode as chunk_is. subst chunk. apply storev_is_a_store, Mem.store_valid_access_3 in store.
    destruct store as [permitted _]. apply Mem.perm_cur_max. eapply Mem.perm_implies; [apply permitted; simpl; lia | constructor].
  - discriminate.
  - match goal with store : store_bitfield _ _ _ _ _ _ _ _ _ _ |- _ => inversion store; subst end.
    match goal with store : Mem.storev _ _ _ _ = _ |- _ => apply storev_is_a_store, Mem.store_valid_access_3 in store; destruct store as [permitted _] end.
    apply Mem.perm_cur_max. eapply Mem.perm_implies; [apply permitted; split; [lia |] | constructor].
    match goal with |- _ < _ + size_chunk ?chunk => pose proof (size_chunk_pos chunk) end. lia.
Qed.

(* ---- Loops that make one turn at least ---- *)

Lemma number_zero : forall value, number value = 0 -> (exists n, value = Vlong n) -> value = Vlong Int64.zero.
Proof.
  intros value is_zero [n value_is]. subst value. simpl in is_zero. rewrite <- (Int64.repr_unsigned n), is_zero. reflexivity.
Qed.

Lemma stops_from_zero : forall ge e counter bound le m,
  typeof bound = tulong \/ typeof bound = tuint -> is_zero counter le ->
  stops ge e (Sifthenelse (Ebinop Olt (Etempvar counter tulong) bound tint) Sskip Sbreak) le m ->
  exists limit, eval_expr ge e le m bound limit /\ number limit = 0.
Proof.
  intros ge e counter bound le m kinds [start [start_is zero]] [condition [value [same [evaluated says]]]].
  injection same as same. subst condition.
  destruct (binary_value _ _ _ _ _ _ _ _ _ evaluated) as [left [right [left_is [right_is compared]]]].
  apply temporary_value in left_is. assert (left = start) by congruence. subst left.
  exists right. split; [exact right_is |]. simpl typeof in compared, says.
  assert (from_long : forall a b, number (Vlong a) = 0 -> bool_val (Val.of_bool (Int64.ltu a b)) tint m = Some false ->
    Int64.unsigned b = 0).
  { intros a b a_is said. simpl in a_is. unfold Int64.ltu in said.
    destruct (zlt (Int64.unsigned a) (Int64.unsigned b)); [discriminate said |].
    pose proof (Int64.unsigned_range b). lia. }
  destruct kinds as [bound_is | bound_is]; rewrite bound_is in compared;
    destruct start; destruct right; try discriminate compared; injection compared as answer_is; subst value.
  - eapply from_long; eassumption.
  - simpl number. rewrite <- word_as_long. eapply from_long; eassumption.
Qed.
