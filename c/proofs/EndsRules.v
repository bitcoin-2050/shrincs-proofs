(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The rules to prove that C ends: one for each form of statement. They say nothing of what the memory holds, but that
   no array grows. *)

From Stdlib Require Import List Lia ZArith.
From compcert Require Import Coqlib Maps Integers Values AST Memory Globalenvs Ctypes Cop Clight.
From ShrincsProofsC Require Import Ends.

(* ---- Every run comes to a state ---- *)

Inductive comes_to (ge : genv) (goal : state -> Prop) (now : state) : Prop :=
  | comes_now : goal now -> comes_to ge goal now
  | comes_later : (forall next, any_step ge now next -> comes_to ge goal next) -> comes_to ge goal now.

Lemma comes_to_nothing_ends : forall ge now, comes_to ge (fun _ => False) now -> ends ge now.
Proof. intros ge now comes. induction comes as [now [] | now _ hypothesis]. constructor. exact hypothesis. Qed.

(* To end is asked for real: a loop that never stops does not. *)
Lemma endless_loop_does_not_end : forall ge f k e le m, ~ ends ge (State f (Sloop Sskip Sskip) k e le m).
Proof.
  intros ge f k e le m ended. remember (State f (Sloop Sskip Sskip) k e le m) as now eqn:start.
  assert (never : forall state, ends ge state -> state = State f (Sloop Sskip Sskip) k e le m \/
    state = State f Sskip (Kloop1 Sskip Sskip k) e le m \/ state = State f Sskip (Kloop2 Sskip Sskip k) e le m -> False).
  { intros state state_ends. induction state_ends as [state _ hypothesis]. intros [at_loop | [in_body | in_next]]; subst state.
    - eapply hypothesis; [apply where_loop | auto].
    - eapply hypothesis; [apply where_end_of_body; auto | auto].
    - eapply hypothesis; [apply where_next_turn | auto]. }
  exact (never now ended (or_introl start)).
Qed.

(* ---- Permissions along a run ---- *)

Lemma permissions_kept : forall m, no_new_permission m m.
Proof. intros m block valid. auto. Qed.

Lemma permissions_chain : forall first second third,
  no_new_permission first second -> no_new_permission second third -> no_new_permission first third.
Proof.
  intros first second third early late block valid.
  destruct (early block valid) as [still_valid fewer].
  destruct (late block still_valid) as [valid_after even_fewer]. auto.
Qed.

Lemma storebytes_gives_no_permission : forall m block offset bytes m',
  Mem.storebytes m block offset bytes = Some m' -> no_new_permission m m'.
Proof.
  intros m block offset bytes m' stored other valid. split.
  - eapply Mem.storebytes_valid_block_1; eassumption.
  - intros. eapply Mem.perm_storebytes_2; eassumption.
Qed.

Lemma store_gives_no_permission : forall chunk m block offset value m',
  Mem.store chunk m block offset value = Some m' -> no_new_permission m m'.
Proof.
  intros chunk m block offset value m' stored other valid. split.
  - eapply Mem.store_valid_block_1; eassumption.
  - intros. eapply Mem.perm_store_2; eassumption.
Qed.

Lemma storev_is_a_store : forall chunk m block offset value m',
  Mem.storev chunk m (Vptr block offset) value = Some m' ->
  Mem.store chunk m block (Ptrofs.unsigned offset) value = Some m'.
Proof.
  intros chunk m block offset value m' stored. simpl in stored.
  destruct (zle (Ptrofs.unsigned offset + size_chunk chunk) Ptrofs.modulus); [exact stored | discriminate].
Qed.

Lemma assign_gives_no_permission : forall ce type m block offset bits value m',
  assign_loc ce type m block offset bits value m' -> no_new_permission m m'.
Proof.
  intros ce type m block offset bits value m' assigned.
  destruct assigned as [value chunk m' _ stored | | sz sg pos width value m' stored_value stored].
  - eapply store_gives_no_permission, storev_is_a_store. exact stored.
  - eapply storebytes_gives_no_permission. eassumption.
  - inversion stored. subst. eapply store_gives_no_permission, storev_is_a_store. eassumption.
Qed.

Lemma alloc_gives_no_permission : forall m low high m' block,
  Mem.alloc m low high = (m', block) -> no_new_permission m m'.
Proof.
  intros m low high m' block allocated other valid. split.
  - eapply Mem.valid_block_alloc; eassumption.
  - intros offset kind permitted. eapply Mem.perm_alloc_4; [eassumption | exact permitted |].
    intros same. subst other. eapply Mem.fresh_block_alloc; eassumption.
Qed.

Lemma alloc_variables_gives_no_permission : forall ge e m variables e' m',
  alloc_variables ge e m variables e' m' -> no_new_permission m m'.
Proof.
  intros ge e m variables e' m' allocated. induction allocated; [apply permissions_kept |].
  eapply permissions_chain; [eapply alloc_gives_no_permission |]; eassumption.
Qed.

Lemma free_list_gives_no_permission : forall blocks m m',
  Mem.free_list m blocks = Some m' -> no_new_permission m m'.
Proof.
  induction blocks as [| [[block low] high] others hypothesis]; simpl; intros m m' freed.
  - injection freed as same. subst. apply permissions_kept.
  - destruct (Mem.free m block low high) as [middle |] eqn:one_freed; [| discriminate].
    eapply permissions_chain; [| eapply hypothesis; exact freed].
    intros other valid. split.
    + eapply Mem.valid_block_free_1; eassumption.
    + intros. eapply Mem.perm_free_3; eassumption.
Qed.

(* ---- Statements ---- *)

(* What is known of the temporary variables and of the memory at each way out of a statement. *)
Record ways_out : Type := { falls : temp_env -> mem -> Prop; breaks : temp_env -> mem -> Prop;
                            continues : temp_env -> mem -> Prop; returns : mem -> Prop }.

(* From these temporary variables and this memory, every run of the statement comes out, one of these ways. It is said
   with what follows the statement: if that comes to a state from each way out, the whole does. *)
Definition statement_ends (ge : genv) (e : env) (s : statement) (le : temp_env) (m : mem) (out : ways_out) : Prop :=
  forall goal f k,
    (forall le' m', falls out le' m' -> comes_to ge goal (State f Sskip k e le' m')) ->
    (forall le' m', breaks out le' m' -> comes_to ge goal (State f Sbreak k e le' m')) ->
    (forall le' m', continues out le' m' -> comes_to ge goal (State f Scontinue k e le' m')) ->
    (forall answer m', returns out m' -> comes_to ge goal (Returnstate answer (call_cont k) m')) ->
    comes_to ge goal (State f s k e le m).

(* The same for a call: what it accepts, and what is known of its arguments once it has returned. *)
Definition function_ends (ge : genv) (called : fundef) (accepts shows : list val -> mem -> Prop) : Prop :=
  forall goal k arguments m, is_call_cont k -> accepts arguments m ->
    (forall answer m', no_new_permission m m' -> shows arguments m -> comes_to ge goal (Returnstate answer k m')) ->
    comes_to ge goal (Callstate called arguments k m).

Definition anything : list val -> mem -> Prop := fun _ _ => True.

Ltac impossible := match goal with
  | found : _ \/ _ |- _ => destruct found; discriminate
  | call_end : is_call_cont _ |- _ => contradiction call_end
  end.
(* Takes one step, whatever it is: one goal for each rule that applies. *)
Ltac next_step := apply comes_later; intros state_after step; inversion step; subst; clear step; try impossible.

Lemma weaker_ways_out : forall ge e s le m (strong weak : ways_out),
  statement_ends ge e s le m strong ->
  (forall le' m', falls strong le' m' -> falls weak le' m') ->
  (forall le' m', breaks strong le' m' -> breaks weak le' m') ->
  (forall le' m', continues strong le' m' -> continues weak le' m') ->
  (forall m', returns strong m' -> returns weak m') ->
  statement_ends ge e s le m weak.
Proof. intros ge e s le m strong weak strongly fall break continue return_ goal f k. intros. apply strongly; auto. Qed.

Lemma skip_ends : forall ge e le m out, falls out le m -> statement_ends ge e Sskip le m out.
Proof. intros ge e le m out fall goal f k falling _ _ _. apply falling. exact fall. Qed.

Lemma break_ends : forall ge e le m out, breaks out le m -> statement_ends ge e Sbreak le m out.
Proof. intros ge e le m out break goal f k _ breaking _ _. apply breaking. exact break. Qed.

Lemma continue_ends : forall ge e le m out, continues out le m -> statement_ends ge e Scontinue le m out.
Proof. intros ge e le m out continue goal f k _ _ continuing _. apply continuing. exact continue. Qed.

Lemma assign_ends : forall ge e target source le m out,
  (forall block offset bits value stored m',
    eval_lvalue ge e le m target block offset bits ->
    eval_expr ge e le m source value ->
    sem_cast value (typeof source) (typeof target) m = Some stored ->
    assign_loc ge (typeof target) m block offset bits stored m' -> falls out le m') ->
  statement_ends ge e (Sassign target source) le m out.
Proof. intros ge e target source le m out fall goal f k falling _ _ _. next_step. apply falling. eauto. Qed.

Lemma set_ends : forall ge e id source le m out,
  (forall value, eval_expr ge e le m source value -> falls out (PTree.set id value le) m) ->
  statement_ends ge e (Sset id source) le m out.
Proof. intros ge e id source le m out fall goal f k falling _ _ _. next_step. apply falling. auto. Qed.

Lemma builtin_ends : forall ge e result instruction types arguments le m out,
  (forall answer m', no_new_permission m m' -> falls out (set_opttemp result answer le) m') ->
  statement_ends ge e (Sbuiltin result instruction types arguments) le m out.
Proof. intros ge e result instruction types arguments le m out fall goal f k falling _ _ _. next_step. apply falling. auto. Qed.

Lemma if_ends : forall ge e condition yes no le m out,
  (forall value is_true, eval_expr ge e le m condition value ->
    bool_val value (typeof condition) m = Some is_true ->
    statement_ends ge e (if is_true then yes else no) le m out) ->
  statement_ends ge e (Sifthenelse condition yes no) le m out.
Proof. intros ge e condition yes no le m out branches goal f k. intros. next_step. eapply branches; eauto. Qed.

Lemma return_ends : forall ge e answer le m out,
  (forall m', no_new_permission m m' -> returns out m') -> statement_ends ge e (Sreturn answer) le m out.
Proof.
  intros ge e answer le m out return_ goal f k _ _ _ returning.
  next_step; apply returning, return_; eapply free_list_gives_no_permission; eassumption.
Qed.

Lemma sequence_ends : forall ge e first second le m out,
  statement_ends ge e first le m
    {| falls := fun le' m' => statement_ends ge e second le' m' out; breaks := breaks out; continues := continues out;
       returns := returns out |} ->
  statement_ends ge e (Ssequence first second) le m out.
Proof.
  intros ge e first second le m out both goal f k falling breaking continuing returning.
  next_step. apply both; simpl.
  - intros le' m' rest. next_step. apply rest; assumption.
  - intros le' m' break. next_step. auto.
  - intros le' m' continue. next_step. auto.
  - exact returning.
Qed.

(* A loop ends when something goes down at each turn and never below zero. `known left le m` is what is known at the
   start of a turn, when `left` is what still can go down. *)
Lemma loop_ends : forall ge e body next out (known : Z -> temp_env -> mem -> Prop),
  (forall left le m, known left le m ->
    let after_body le' m' := statement_ends ge e next le' m'
      {| falls := fun le2 m2 => exists lower, (0 <= lower < left)%Z /\ known lower le2 m2; breaks := falls out;
         continues := fun _ _ => True; returns := returns out |} in
    statement_ends ge e body le m
      {| falls := after_body; breaks := falls out; continues := after_body; returns := returns out |}) ->
  forall left le m, known left le m -> statement_ends ge e (Sloop body next) le m out.
Proof.
  intros ge e body next out known turn left le m start goal f k falling breaking continuing returning.
  revert le m start. induction left as [left shorter] using (well_founded_induction (Zwf.Zwf_well_founded 0)).
  intros le m start. next_step.
  assert (after : forall le' m' left_by, left_by = Sskip \/ left_by = Scontinue ->
    statement_ends ge e next le' m'
      {| falls := fun le2 m2 => exists lower, (0 <= lower < left)%Z /\ known lower le2 m2; breaks := falls out;
         continues := fun _ _ => True; returns := returns out |} ->
    comes_to ge goal (State f left_by (Kloop1 body next k) e le' m')).
  { intros le' m' left_by way rest. next_step;
      try (destruct way; discriminate); try impossible.
    apply rest; simpl.
    - intros le2 m2 [lower [less again]]. next_step.
      apply shorter with lower; [unfold Zwf.Zwf; lia | exact again].
    - intros le2 m2 fall. next_step. auto.
    - intros le2 m2 _. next_step.
    - exact returning. }
  apply (turn left le m start); simpl.
  - intros le' m' rest. apply after; auto.
  - intros le' m' fall. next_step. auto.
  - intros le' m' rest. apply after; auto.
  - exact returning.
Qed.

(* ---- Calls ---- *)

Lemma call_ends : forall ge e result callee arguments le m out,
  (forall types answer_type convention pointer values called,
    classify_fun (typeof callee) = fun_case_f types answer_type convention ->
    eval_expr ge e le m callee pointer ->
    eval_exprlist ge e le m arguments types values ->
    Genv.find_funct ge pointer = Some called ->
    type_of_fundef called = Tfunction types answer_type convention ->
    exists accepts shows, function_ends ge called accepts shows /\ accepts values m /\
      forall answer m', no_new_permission m m' -> shows values m -> falls out (set_opttemp result answer le) m') ->
  statement_ends ge e (Scall result callee arguments) le m out.
Proof.
  intros ge e result callee arguments le m out calls goal f k falling _ _ _. next_step.
  edestruct calls as [accepts [shows [called_ends [accepted fall]]]]; try eassumption.
  apply called_ends with (1 := I) (2 := accepted). intros answer m' fewer shown.
  next_step. apply falling. auto.
Qed.

Lemma outside_ends : forall ge called types answer_type convention,
  function_ends ge (External called types answer_type convention) anything anything.
Proof. intros ge called types answer_type convention goal k arguments m _ _ back. next_step. apply back; [assumption | exact I]. Qed.

(* The variables of a function that are in memory are those it declares. *)
Definition only_declared (variables : list ident) (e : env) : Prop :=
  forall id, e!id <> None -> In id variables.

Lemma alloc_variables_declared : forall ge e m variables e' m',
  alloc_variables ge e m variables e' m' ->
  forall id, e'!id <> None -> e!id <> None \/ In id (var_names variables).
Proof.
  intros ge e m variables e' m' allocated. induction allocated; intros other present; [auto |].
  destruct (IHallocated other present) as [before | declared]; simpl; [| auto].
  rewrite PTree.gsspec in before. destruct (peq other id); [subst; auto | auto].
Qed.

Lemma function_body_ends : forall ge f (accepts shows : list val -> mem -> Prop),
  (forall arguments m e le m', accepts arguments m -> function_entry2 ge f arguments m e le m' ->
    no_new_permission m m' -> only_declared (var_names (fn_vars f)) e ->
    let back last := no_new_permission m' last /\ shows arguments m in
    statement_ends ge e (fn_body f) le m'
      {| falls := fun _ last => back last; breaks := fun _ _ => True; continues := fun _ _ => True; returns := back |}) ->
  function_ends ge (Internal f) accepts shows.
Proof.
  intros ge f accepts shows body goal k arguments m call_end accepted returning. next_step.
  match goal with entered : function_entry2 _ _ _ _ _ _ _ |- _ => rename entered into entry end.
  assert (fewer : no_new_permission m m').
  { destruct entry. eapply alloc_variables_gives_no_permission. eassumption. }
  assert (declared : only_declared (var_names (fn_vars f)) e).
  { intros id present. destruct entry as [_ _ _ allocated _].
    destruct (alloc_variables_declared _ _ _ _ _ _ allocated id present) as [before | found]; [| exact found].
    rewrite PTree.gempty in before. contradiction. }
  apply (body _ _ _ _ _ accepted entry fewer declared); simpl.
  - intros le' last [fewer_still shown]. next_step; try (destruct k; contradiction call_end).
    apply returning; [| exact shown].
    eapply permissions_chain; [eapply permissions_chain; eassumption |].
    eapply free_list_gives_no_permission; eassumption.
  - intros le' last _. next_step; destruct k; contradiction call_end.
  - intros le' last _. next_step; destruct k; contradiction call_end.
  - intros answer last [fewer_still shown]. replace (call_cont k) with k by (destruct k; easy).
    apply returning; [| exact shown]. eapply permissions_chain; eassumption.
Qed.
