(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* What it means that a call in C ends, on the semantics of CompCert that VST uses.

   VST proves that an answer is right, if there is one: a loop that never stops is correct for it. That a call
   ends is proved apart, on the same steps. *)

From Stdlib Require Import List Relation_Operators.
From compcert Require Import Coqlib Maps Values AST Memory Globalenvs Ctypes Cop Clight.

(* ---- The steps ---- *)

(* The steps of Clight, rule for rule (`Clight.step`, with the parameters of a function in temporary variables, as
   VST reads them). Only what the code of this library does not say is left open: `outside called arguments before
   answer after` says what a function outside the program, or an instruction of the compiler, may do. *)
Inductive step_where (outside : external_function -> list val -> mem -> val -> mem -> Prop) (ge : genv)
  : state -> state -> Prop :=
  | where_assign : forall f target source k e le m block offset bits value stored m',
      eval_lvalue ge e le m target block offset bits ->
      eval_expr ge e le m source value ->
      sem_cast value (typeof source) (typeof target) m = Some stored ->
      assign_loc ge (typeof target) m block offset bits stored m' ->
      step_where outside ge (State f (Sassign target source) k e le m) (State f Sskip k e le m')
  | where_set : forall f id source k e le m value,
      eval_expr ge e le m source value ->
      step_where outside ge (State f (Sset id source) k e le m) (State f Sskip k e (PTree.set id value le) m)
  | where_call : forall f result callee arguments k e le m types answer_type convention pointer values called,
      classify_fun (typeof callee) = fun_case_f types answer_type convention ->
      eval_expr ge e le m callee pointer ->
      eval_exprlist ge e le m arguments types values ->
      Genv.find_funct ge pointer = Some called ->
      type_of_fundef called = Tfunction types answer_type convention ->
      step_where outside ge (State f (Scall result callee arguments) k e le m)
        (Callstate called values (Kcall result f e le k) m)
  | where_builtin : forall f result instruction types arguments k e le m values answer m',
      eval_exprlist ge e le m arguments types values ->
      outside instruction values m answer m' ->
      step_where outside ge (State f (Sbuiltin result instruction types arguments) k e le m)
        (State f Sskip k e (set_opttemp result answer le) m')
  | where_sequence : forall f first second k e le m,
      step_where outside ge (State f (Ssequence first second) k e le m) (State f first (Kseq second k) e le m)
  | where_skip_sequence : forall f second k e le m,
      step_where outside ge (State f Sskip (Kseq second k) e le m) (State f second k e le m)
  | where_continue_sequence : forall f second k e le m,
      step_where outside ge (State f Scontinue (Kseq second k) e le m) (State f Scontinue k e le m)
  | where_break_sequence : forall f second k e le m,
      step_where outside ge (State f Sbreak (Kseq second k) e le m) (State f Sbreak k e le m)
  | where_if : forall f condition yes no k e le m value is_true,
      eval_expr ge e le m condition value ->
      bool_val value (typeof condition) m = Some is_true ->
      step_where outside ge (State f (Sifthenelse condition yes no) k e le m)
        (State f (if is_true then yes else no) k e le m)
  | where_loop : forall f body next k e le m,
      step_where outside ge (State f (Sloop body next) k e le m) (State f body (Kloop1 body next k) e le m)
  | where_end_of_body : forall f body next k e le m left_by,
      left_by = Sskip \/ left_by = Scontinue ->
      step_where outside ge (State f left_by (Kloop1 body next k) e le m) (State f next (Kloop2 body next k) e le m)
  | where_break_body : forall f body next k e le m,
      step_where outside ge (State f Sbreak (Kloop1 body next k) e le m) (State f Sskip k e le m)
  | where_next_turn : forall f body next k e le m,
      step_where outside ge (State f Sskip (Kloop2 body next k) e le m) (State f (Sloop body next) k e le m)
  | where_break_next : forall f body next k e le m,
      step_where outside ge (State f Sbreak (Kloop2 body next k) e le m) (State f Sskip k e le m)
  | where_return_nothing : forall f k e le m m',
      Mem.free_list m (blocks_of_env ge e) = Some m' ->
      step_where outside ge (State f (Sreturn None) k e le m) (Returnstate Vundef (call_cont k) m')
  | where_return : forall f answer k e le m value returned m',
      eval_expr ge e le m answer value ->
      sem_cast value (typeof answer) (fn_return f) m = Some returned ->
      Mem.free_list m (blocks_of_env ge e) = Some m' ->
      step_where outside ge (State f (Sreturn (Some answer)) k e le m) (Returnstate returned (call_cont k) m')
  | where_end_of_function : forall f k e le m m',
      is_call_cont k ->
      Mem.free_list m (blocks_of_env ge e) = Some m' ->
      step_where outside ge (State f Sskip k e le m) (Returnstate Vundef k m')
  | where_switch : forall f selector cases k e le m value number,
      eval_expr ge e le m selector value ->
      sem_switch_arg value (typeof selector) = Some number ->
      step_where outside ge (State f (Sswitch selector cases) k e le m)
        (State f (seq_of_labeled_statement (select_switch number cases)) (Kswitch k) e le m)
  | where_end_of_switch : forall f left_by k e le m,
      left_by = Sskip \/ left_by = Sbreak ->
      step_where outside ge (State f left_by (Kswitch k) e le m) (State f Sskip k e le m)
  | where_continue_switch : forall f k e le m,
      step_where outside ge (State f Scontinue (Kswitch k) e le m) (State f Scontinue k e le m)
  | where_label : forall f label labelled k e le m,
      step_where outside ge (State f (Slabel label labelled) k e le m) (State f labelled k e le m)
  | where_goto : forall f label k e le m found k',
      find_label label (fn_body f) (call_cont k) = Some (found, k') ->
      step_where outside ge (State f (Sgoto label) k e le m) (State f found k' e le m)
  | where_enter : forall f arguments k m e le m',
      function_entry2 ge f arguments m e le m' ->
      step_where outside ge (Callstate (Internal f) arguments k m) (State f (fn_body f) k e le m')
  | where_outside : forall called types answer_type convention arguments k m answer m',
      outside called arguments m answer m' ->
      step_where outside ge (Callstate (External called types answer_type convention) arguments k m)
        (Returnstate answer k m')
  | where_back : forall answer result f e le k m,
      step_where outside ge (Returnstate answer (Kcall result f e le k) m)
        (State f Sskip k e (set_opttemp result answer le) m).

(* ---- What the outside may do ---- *)

(* No block of memory goes away, and none is given a permission it did not have: an array does not grow. CompCert asks
   it of every function that is not in the program (`Events.extcall_properties`, `ec_valid_block` and `ec_max_perm`). *)
Definition no_new_permission (before after : mem) : Prop :=
  forall block, Mem.valid_block before block ->
    Mem.valid_block after block /\
    forall offset kind, Mem.perm after block offset Max kind -> Mem.perm before block offset Max kind.

(* Nothing else is asked: any answer, and any content of the memory. *)
Definition any_step : genv -> state -> state -> Prop :=
  step_where (fun _ _ before _ after => no_new_permission before after).

(* ---- To end ---- *)

(* Every run from this state is finite, whatever way each step goes. *)
Definition ends (ge : genv) (now : state) : Prop := Acc (fun next current => any_step ge current next) now.

(* ---- To return ---- *)

Definition behaviour : Type := external_function -> list val -> mem -> val -> mem -> Prop.

(* The function called has given its answer to what was waiting for it. *)
Definition has_returned (k : cont) (now : state) : Prop := exists answer m, now = Returnstate answer k m.

(* No run from this state is ever stuck before the function has returned. *)
Definition never_stuck (outside : behaviour) (ge : genv) (k : cont) (now : state) : Prop :=
  forall later, clos_refl_trans state (step_where outside ge) now later ->
    has_returned k later \/ exists next, step_where outside ge later next.

(* Whatever way each step goes, the run has a next step until the function returns, and it does return. *)
Inductive always_returns (outside : behaviour) (ge : genv) (k : cont) (now : state) : Prop :=
  | returned : has_returned k now -> always_returns outside ge k now
  | goes_on : (exists next, step_where outside ge now next) ->
      (forall next, step_where outside ge now next -> always_returns outside ge k next) -> always_returns outside ge k now.

Definition makes_no_array_grow (outside : behaviour) : Prop :=
  forall called arguments before answer after, outside called arguments before answer after -> no_new_permission before after.
