(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* Most of the loops of the library are `for (i = start; i < bound; i++)`, and nothing else writes `i`: they end
   whatever the bound is, and whatever the memory holds. `always_ends` reads a statement and answers true only when
   all its loops are of this form and all its calls go to functions known to end. It is a function of Rocq, and it is
   proved here: when it answers true, the statement ends. *)

From Stdlib Require Import List Lia ZArith Bool.
From compcert Require Import Coqlib Maps Integers Values AST Memory Globalenvs Ctypes Cop Clight Clightdefs.
From ShrincsProofsC Require Import Ends EndsRules.
Import ListNotations.
Local Open Scope Z_scope.

(* ---- What a statement writes ---- *)

Definition written_by_call (result : option ident) : list ident :=
  match result with Some id => [id] | None => [] end.

Fixpoint written (s : statement) : list ident :=
  match s with
  | Sset id _ => [id]
  | Scall result _ _ | Sbuiltin result _ _ _ => written_by_call result
  | Ssequence first second | Sifthenelse _ first second | Sloop first second => written first ++ written second
  | _ => []
  end.

(* Whether a `return` is in it. *)
Fixpoint returning (s : statement) : bool :=
  match s with
  | Sreturn _ => true
  | Ssequence first second | Sifthenelse _ first second | Sloop first second => returning first || returning second
  | _ => false
  end.

Definition same_but (ids : list ident) (before after : temp_env) : Prop :=
  forall id, ~ In id ids -> after!id = before!id.

Definition quiet (ids : list ident) (le : temp_env) (m : mem) (le' : temp_env) (m' : mem) : Prop :=
  same_but ids le le' /\ no_new_permission m m'.

(* Whatever the way out, only these variables have changed, and no array has grown. *)
Definition quiet_ways (ids : list ident) (may_return : bool) (le : temp_env) (m : mem) : ways_out :=
  {| falls := quiet ids le m; breaks := quiet ids le m; continues := quiet ids le m;
     returns := fun m' => may_return = true /\ no_new_permission m m' |}.

Lemma quiet_from_start : forall ids le m, quiet ids le m le m.
Proof. intros ids le m. split; [intros id _; reflexivity | apply permissions_kept]. Qed.

Lemma quiet_chain : forall ids le m le1 m1 le2 m2,
  quiet ids le m le1 m1 -> quiet ids le1 m1 le2 m2 -> quiet ids le m le2 m2.
Proof.
  intros ids le m le1 m1 le2 m2 [same_early fewer_early] [same_late fewer_late]. split.
  - intros id other. rewrite same_late, same_early by exact other. reflexivity.
  - eapply permissions_chain; eassumption.
Qed.

Lemma quiet_more : forall ids more le m le' m',
  quiet ids le m le' m' -> incl ids more -> quiet more le m le' m'.
Proof. intros ids more le m le' m' [same fewer] included. split; [intros id other; apply same; auto | exact fewer]. Qed.

Lemma quiet_result : forall result le m answer m',
  no_new_permission m m' -> quiet (written_by_call result) le m (set_opttemp result answer le) m'.
Proof.
  intros result le m answer m' fewer. split; [| exact fewer].
  destruct result as [id |]; intros other outside; [| reflexivity]. apply PTree.gso. simpl in outside. intuition congruence.
Qed.

(* ---- Counters ---- *)

Definition number (value : val) : Z :=
  match value with Vint n => Int.unsigned n | Vlong n => Int64.unsigned n | _ => 0 end.

Definition highest (kind : type) : Z := if type_eq kind tulong then Int64.max_unsigned else Int.max_unsigned.

Definition is_type (wanted given : type) : bool := proj_sumbool (type_eq given wanted).

(* `counter < bound`, or out of the loop: the counter, when it is compared on all its bits. *)
Definition stays_below (guard : statement) : option (ident * type) :=
  match guard with
  | Sifthenelse (Ebinop Olt (Etempvar counter kind) bound answer) Sskip Sbreak =>
      if is_type tint answer
         && (is_type tulong kind && (is_type tulong (typeof bound) || is_type tuint (typeof bound))
             || is_type tuint kind && is_type tuint (typeof bound))
      then Some (counter, kind) else None
  | _ => None
  end.

(* `counter++`. *)
Definition adds_one (next : statement) : option (ident * type) :=
  match next with
  | Sset target (Ebinop Oadd (Etempvar counter kind) (Econst_int one one_kind) sum_kind) =>
      if proj_sumbool (ident_eq target counter) && Int.eq one Int.one && is_type tint one_kind && is_type kind sum_kind
      then Some (counter, kind) else None
  | _ => None
  end.

Lemma is_type_says : forall wanted given, is_type wanted given = true -> given = wanted.
Proof. intros wanted given says. unfold is_type in says. destruct (type_eq given wanted); [assumption | discriminate]. Qed.

Ltac read_booleans := repeat match goal with
  | both : (_ && _) = true |- _ => apply andb_prop in both; destruct both
  | one_of : (_ || _) = true |- _ => apply orb_prop in one_of; destruct one_of
  | says : is_type _ _ = true |- _ => apply is_type_says in says
  end.

Lemma temporary_value : forall ge e le m id kind value,
  eval_expr ge e le m (Etempvar id kind) value -> le!id = Some value.
Proof.
  intros ge e le m id kind value evaluated. inversion evaluated; subst; [assumption |].
  match goal with place : eval_lvalue _ _ _ _ (Etempvar _ _) _ _ _ |- _ => inversion place end.
Qed.

Lemma binary_value : forall ge e le m operator left right kind value,
  eval_expr ge e le m (Ebinop operator left right kind) value ->
  exists left_value right_value, eval_expr ge e le m left left_value /\ eval_expr ge e le m right right_value /\
    sem_binary_operation ge operator left_value (typeof left) right_value (typeof right) m = Some value.
Proof.
  intros ge e le m operator left right kind value evaluated. inversion evaluated; subst; [eauto |].
  match goal with place : eval_lvalue _ _ _ _ (Ebinop _ _ _ _) _ _ _ |- _ => inversion place end.
Qed.

Lemma constant_value : forall ge e le m constant kind value,
  eval_expr ge e le m (Econst_int constant kind) value -> value = Vint constant.
Proof.
  intros ge e le m constant kind value evaluated. inversion evaluated; subst; [reflexivity |].
  match goal with place : eval_lvalue _ _ _ _ (Econst_int _ _) _ _ _ |- _ => inversion place end.
Qed.

Lemma word_as_long : forall word, Int64.unsigned (Int64.repr (Int.unsigned word)) = Int.unsigned word.
Proof.
  intros word. apply Int64.unsigned_repr. pose proof (Int.unsigned_range_2 word).
  change Int.max_unsigned with 4294967295 in *. change Int64.max_unsigned with 18446744073709551615. lia.
Qed.

(* A counter that is below something of its own type is not the highest number of this type. *)
Lemma below_says : forall ge (left right : val) kind bound_kind m answer,
  kind = tulong /\ (bound_kind = tulong \/ bound_kind = tuint) \/ kind = tuint /\ bound_kind = tuint ->
  sem_binary_operation ge Olt left kind right bound_kind m = Some answer -> bool_val answer tint m = Some true ->
  number left < number right <= highest kind /\
  (kind = tulong /\ (exists n, left = Vlong n) \/ kind = tuint /\ (exists n, left = Vint n)).
Proof.
  intros ge left right kind bound_kind m answer kinds compared holds.
  assert (below_long : forall a b, bool_val (Val.of_bool (Int64.ltu a b)) tint m = Some true ->
    Int64.unsigned a < Int64.unsigned b <= Int64.max_unsigned).
  { intros a b said. unfold Int64.ltu in said. destruct (zlt (Int64.unsigned a) (Int64.unsigned b)); [| discriminate said].
    pose proof (Int64.unsigned_range_2 b). lia. }
  assert (below_word : forall a b, bool_val (Val.of_bool (Int.ltu a b)) tint m = Some true ->
    Int.unsigned a < Int.unsigned b <= Int.max_unsigned).
  { intros a b said. unfold Int.ltu in said. destruct (zlt (Int.unsigned a) (Int.unsigned b)); [| discriminate said].
    pose proof (Int.unsigned_range_2 b). lia. }
  destruct kinds as [[kind_is [bound_is | bound_is]] | [kind_is bound_is]]; subst;
    destruct left; destruct right; try discriminate compared; injection compared as answer_is; subst answer;
    (split; [| eauto]).
  - apply below_long. exact holds.
  - apply below_long in holds. simpl number. rewrite <- word_as_long. exact holds.
  - apply below_word. exact holds.
Qed.

Lemma one_more : forall ge left kind m sum,
  kind = tulong /\ (exists n, left = Vlong n) \/ kind = tuint /\ (exists n, left = Vint n) ->
  sem_binary_operation ge Oadd left kind (Vint Int.one) tint m = Some sum -> number left < highest kind ->
  number sum = number left + 1.
Proof.
  intros ge left kind m sum [[kind_is [n left_is]] | [kind_is [n left_is]]] added room; subst;
    injection added as sum_is; subst sum; simpl in *.
  - change (highest tulong) with Int64.max_unsigned in room. unfold Int64.add.
    change (Int64.unsigned (Int64.repr (Int.signed Int.one))) with 1.
    apply Int64.unsigned_repr. pose proof (Int64.unsigned_range n). lia.
  - change (highest tuint) with Int.max_unsigned in room. unfold Int.add. change (Int.unsigned Int.one) with 1.
    apply Int.unsigned_repr. pose proof (Int.unsigned_range n). lia.
Qed.

(* The guard `if (condition) ; else break;` stops the loop. *)
Definition stops (ge : genv) (e : env) (guard : statement) (le : temp_env) (m : mem) : Prop :=
  exists condition value, guard = Sifthenelse condition Sskip Sbreak /\ eval_expr ge e le m condition value /\
    bool_val value (typeof condition) m = Some false.

(* What the guard says when it lets the loop go on. *)
Lemma guard_ends : forall ge e guard counter kind le m (out : ways_out),
  stays_below guard = Some (counter, kind) ->
  (forall value, le!counter = Some value ->
    kind = tulong /\ (exists n, value = Vlong n) \/ kind = tuint /\ (exists n, value = Vint n) ->
    (exists condition bound limit, guard = Sifthenelse condition Sskip Sbreak /\
      condition = Ebinop Olt (Etempvar counter kind) bound tint /\ eval_expr ge e le m bound limit /\
      number value < number limit <= highest kind) -> falls out le m) ->
  (stops ge e guard le m -> breaks out le m) -> statement_ends ge e guard le m out.
Proof.
  intros ge e guard counter kind le m out reads fall break. unfold stays_below in reads.
  destruct guard as [| | | | | | condition yes no | | | | | | |]; try discriminate reads.
  destruct condition as [| | | | | | | | | operator left bound answer | | | |]; try discriminate reads.
  destruct operator; try discriminate reads.
  destruct left as [| | | | | tested tested_kind | | | | | | | |]; try discriminate reads.
  destruct yes; try discriminate reads. destruct no; try discriminate reads.
  match type of reads with (if ?all then _ else _) = _ => destruct all eqn:kinds; [| discriminate reads] end.
  injection reads as tested_is kind_is. subst tested tested_kind.
  apply andb_prop in kinds. destruct kinds as [answer_is kinds]. apply is_type_says in answer_is. subst answer.
  assert (shape : kind = tulong /\ (typeof bound = tulong \/ typeof bound = tuint) \/ kind = tuint /\ typeof bound = tuint).
  { read_booleans; auto. }
  apply if_ends. intros value is_true evaluated says. destruct is_true.
  - apply skip_ends. destruct (binary_value _ _ _ _ _ _ _ _ _ evaluated) as [left [right [left_is [right_is compared]]]].
    apply temporary_value in left_is. simpl typeof in compared, says.
    destruct (below_says _ _ _ _ _ _ _ shape compared says) as [below form].
    apply (fall left left_is form). eauto 8.
  - apply break_ends, break. eexists _, value. eauto.
Qed.

(* ---- Calls ---- *)

(* A function known to end, by its name, with the highest number that some of its arguments may be. *)
Definition limits : Type := list (nat * Z).
Definition known_function : Type := ident * limits.

Definition within (arguments : list val) (limit : nat * Z) : Prop :=
  exists value, nth_error arguments (fst limit) = Some value /\ number value <= snd limit /\
    ((exists n, value = Vint n) \/ (exists n, value = Vlong n)).

Definition names (ge : genv) (id : ident) (called : fundef) : Prop :=
  exists block, Genv.find_symbol ge id = Some block /\ Genv.find_funct_ptr ge block = Some called.

Definition is_known_to_end (ge : genv) (known : known_function) : Prop :=
  exists called, names ge (fst known) called /\
    function_ends ge called (fun arguments _ => Forall (within arguments) (snd known)) anything.

(* The argument is a constant, and it is within the limit. *)
Definition constant_within (arguments : list expr) (types : list type) (limit : nat * Z) : bool :=
  match nth_error arguments (fst limit), nth_error types (fst limit) with
  | Some (Econst_int constant kind), Some parameter =>
      is_type tuint kind && (is_type tulong parameter || is_type tuint parameter) && (Int.unsigned constant <=? snd limit)
  | _, _ => false
  end.

(* The type of `memset`. `shrincs_wipe_bytes` calls it through a volatile pointer, that nothing here can read: every
   function of this type must be one from outside. *)
Definition memset_type : type := Tfunction (tptr tvoid :: tint :: tulong :: nil) (tptr tvoid) cc_default.

Definition memsets_are_outside (ge : genv) : Prop :=
  forall pointer called, Genv.find_funct ge pointer = Some called -> type_of_fundef called = memset_type ->
    exists name types answer_type convention, called = External name types answer_type convention.

Definition names_declared (variables : list ident) (id : ident) : bool := existsb (fun other => proj_sumbool (ident_eq id other)) variables.

Definition call_ends_here (known : list known_function) (variables : list ident) (callee : expr) (arguments : list expr) : bool :=
  match callee with
  | Evar id (Tfunction types answer_type convention) =>
      negb (names_declared variables id) &&
      existsb (fun candidate => proj_sumbool (ident_eq id (fst candidate)) &&
                                forallb (constant_within arguments types) (snd candidate)) known
  | _ => match classify_fun (typeof callee) with
         | fun_case_f types answer_type convention => is_type memset_type (Tfunction types answer_type convention)
         | _ => false
         end
  end.

(* ---- The checker ---- *)

Definition counts_up (body next : statement) : bool :=
  match body with
  | Ssequence guard _ =>
      match stays_below guard, adds_one next with
      | Some (tested, tested_kind), Some (counter, kind) =>
          proj_sumbool (ident_eq tested counter) && is_type kind tested_kind &&
          negb (names_declared (written body) counter)
      | _, _ => false
      end
  | _ => false
  end.

Fixpoint always_ends (known : list known_function) (variables : list ident) (s : statement) : bool :=
  match s with
  | Sskip | Sbreak | Scontinue | Sreturn _ | Sassign _ _ | Sset _ _ | Sbuiltin _ _ _ _ => true
  | Ssequence first second | Sifthenelse _ first second => always_ends known variables first && always_ends known variables second
  | Scall _ callee arguments => call_ends_here known variables callee arguments
  | Sloop body next => counts_up body next && always_ends known variables body
  | Sswitch _ _ | Slabel _ _ | Sgoto _ => false
  end.

(* ---- The proof of the checker ---- *)

Lemma names_declared_says : forall variables id, names_declared variables id = false -> ~ In id variables.
Proof.
  intros variables id says present. assert (found : names_declared variables id = true); [| congruence].
  apply existsb_exists. exists id. split; [exact present |]. destruct (ident_eq id id); [reflexivity | contradiction].
Qed.

Lemma global_function_value : forall ge e le m variables id types answer_type convention pointer called,
  only_declared variables e -> ~ In id variables ->
  eval_expr ge e le m (Evar id (Tfunction types answer_type convention)) pointer ->
  Genv.find_funct ge pointer = Some called -> names ge id called.
Proof.
  intros ge e le m variables id types answer_type convention pointer called declared outside evaluated found.
  inversion evaluated as [| | | | | | | | | | | place block offset bits value located read]. subst.
  inversion located as [other local_block kind present | other global_block kind absent global | | |]; subst.
  - exfalso. apply outside, declared. congruence.
  - inversion read as [chunk loaded by_value | by_reference | by_copy |]; subst; try discriminate.
    simpl in found. destruct (Ptrofs.eq_dec Ptrofs.zero Ptrofs.zero); [| contradiction]. exists block. auto.
Qed.

Lemma unsigned_cast : forall constant parameter m cast, parameter = tulong \/ parameter = tuint ->
  sem_cast (Vint constant) tuint parameter m = Some cast ->
  number cast = Int.unsigned constant /\ ((exists n, cast = Vint n) \/ (exists n, cast = Vlong n)).
Proof.
  intros constant parameter m cast [parameter_is | parameter_is] cast_is; subst parameter.
  - assert (same : Some cast = Some (Vlong (Int64.repr (Int.unsigned constant)))) by (rewrite <- cast_is; reflexivity).
    injection same as same. subst cast. split; [apply word_as_long | eauto].
  - assert (same : Some cast = Some (Vint constant)) by (rewrite <- cast_is; reflexivity).
    injection same as same. subst cast. split; [reflexivity | eauto].
Qed.

Lemma constant_arguments : forall ge e le m arguments types values limit,
  eval_exprlist ge e le m arguments types values -> constant_within arguments types limit = true -> within values limit.
Proof.
  intros ge e le m arguments types values [position highest_allowed] evaluated.
  unfold constant_within, within. simpl fst. simpl snd. revert position.
  induction evaluated as [| argument others kind kinds value cast values value_is cast_is others_are hypothesis];
    intros position says; [destruct position; discriminate says |].
  destruct position as [| position]; [| exact (hypothesis position says)]. simpl in says |- *.
  destruct argument; try discriminate says. apply constant_value in value_is. subst value.
  exists cast. split; [reflexivity |].
  assert (unsigned : number cast = Int.unsigned i /\ ((exists n, cast = Vint n) \/ (exists n, cast = Vlong n))).
  { read_booleans; subst; eapply unsigned_cast; try exact cast_is; auto. }
  destruct unsigned as [same form]. rewrite same. split; [| exact form]. read_booleans; lia.
Qed.

Lemma known_call_ends : forall ge e known variables result callee arguments le m,
  memsets_are_outside ge -> Forall (is_known_to_end ge) known -> only_declared variables e ->
  call_ends_here known variables callee arguments = true ->
  statement_ends ge e (Scall result callee arguments) le m (quiet_ways (written_by_call result) false le m).
Proof.
  intros ge e known variables result callee arguments le m memsets known_ends declared says.
  apply call_ends. intros types answer_type convention pointer values called classified pointed evaluated found called_type.
  assert (through_pointer : match classify_fun (typeof callee) with
      | fun_case_f types answer_type convention => is_type memset_type (Tfunction types answer_type convention)
      | _ => false end = true ->
    exists accepts shows, function_ends ge called accepts shows /\ accepts values m /\
      forall answer m', no_new_permission m m' -> shows values m ->
        falls (quiet_ways (written_by_call result) false le m) (set_opttemp result answer le) m').
  { rewrite classified. intros is_memset. apply is_type_says in is_memset.
    destruct (memsets _ _ found (eq_trans called_type is_memset)) as [name [? [? [? called_is]]]]. subst called.
    exists anything, anything. split; [apply outside_ends |]. split; [exact I |]. intros. apply quiet_result. assumption. }
  destruct callee as [| | | | id kind | | | | | | | | |]; try exact (through_pointer says).
  destruct kind as [| | | | | | types_named answer_named convention_named | |]; try exact (through_pointer says).
  clear through_pointer. simpl in classified. injection classified as types_are answer_is convention_is. subst types_named answer_named convention_named.
  unfold call_ends_here in says. apply andb_prop in says. destruct says as [global says].
  apply negb_true_iff, names_declared_says in global.
  apply existsb_exists in says. destruct says as [[name its_limits] [listed says]].
  apply andb_prop in says. destruct says as [same constants]. simpl fst in same.
  destruct (ident_eq id name) as [same_name |]; [subst name | discriminate same].
  rewrite Forall_forall in known_ends. destruct (known_ends _ listed) as [other [[block [symbol pointed_by]] other_ends]].
  destruct (global_function_value _ _ _ _ _ _ _ _ _ _ _ declared global pointed found) as [block' [symbol' pointed_by']].
  simpl fst in symbol. rewrite symbol in symbol'. injection symbol' as same_block. subst block'.
  rewrite pointed_by in pointed_by'. injection pointed_by' as same_function. subst other.
  eexists _, _. split; [exact other_ends |]. split; [| intros; apply quiet_result; assumption].
  apply Forall_forall. intros limit within_list. eapply constant_arguments; [eassumption |].
  exact (proj1 (forallb_forall _ _) constants limit within_list).
Qed.

(* A way out where something more has been shown: a fact that does not change any more. *)
Definition and_shows (shown : Prop) (out : ways_out) : ways_out :=
  {| falls := fun le m => falls out le m /\ shown; breaks := fun le m => breaks out le m /\ shown;
     continues := fun le m => continues out le m /\ shown; returns := fun m => returns out m /\ shown |}.

Definition is_zero (counter : ident) (le : temp_env) : Prop := exists value, le!counter = Some value /\ number value = 0.

(* The form of every loop that counts up, with a body proved apart. What its turn from zero shows is known at the
   end, if the guard lets this turn go. *)
Lemma counting_loop_shows : forall ge e guard rest next counter kind le0 m0 ids (shown : Prop),
  counts_up (Ssequence guard rest) next = true -> adds_one next = Some (counter, kind) ->
  incl (written (Sloop (Ssequence guard rest) next)) ids ->
  (forall le m, quiet ids le0 m0 le m -> is_zero counter le -> stops ge e guard le m -> shown) ->
  (forall le m, quiet ids le0 m0 le m ->
    statement_ends ge e rest le m (and_shows (is_zero counter le -> shown) (quiet_ways (written rest) (returning rest) le m))) ->
  forall le m, quiet ids le0 m0 le m -> is_zero counter le \/ shown ->
  statement_ends ge e (Sloop (Ssequence guard rest) next) le m (and_shows shown (quiet_ways ids (returning rest) le0 m0)).
Proof.
  intros ge e guard rest next counter kind le0 m0 ids shown counted next_reads included zero_goes_on rest_ends le m start
    first_turn. unfold counts_up in counted.
  destruct (stays_below guard) as [[tested tested_kind] |] eqn:guard_reads; [| discriminate counted].
  rewrite next_reads in counted.
  apply andb_prop in counted. destruct counted as [counted kept]. apply andb_prop in counted. destruct counted as [same same_kind].
  destruct (ident_eq tested counter) as [same_counter |]; [subst tested | discriminate same].
  apply is_type_says in same_kind. subst tested_kind. apply negb_true_iff, names_declared_says in kept.
  simpl written in *. set (left_to_count := fun environment : temp_env => match environment!counter with
    | Some value => highest kind - number value | None => 0 end).
  apply loop_ends with (left := left_to_count le)
    (known := fun left le m => quiet ids le0 m0 le m /\ left = left_to_count le /\ (is_zero counter le \/ shown)); [| auto].
  clear le m start first_turn. intros left le m [so_far [left_is turn]] after_body.
  assert (again : forall value le' m', le!counter = Some value -> number value < highest kind ->
    kind = tulong /\ (exists n, value = Vlong n) \/ kind = tuint /\ (exists n, value = Vint n) ->
    shown -> quiet (written rest) le m le' m' -> after_body le' m').
  { intros value le' m' value_is room form known_now [unchanged fewer]. unfold after_body, adds_one in *.
    destruct next as [| | target sum | | | | | | | | | | |]; try discriminate next_reads.
    destruct sum as [| | | | | | | | | operator first second sum_kind | | | |]; try discriminate next_reads.
    destruct operator; try discriminate next_reads.
    destruct first as [| | | | | counted counted_kind | | | | | | | |]; try discriminate next_reads.
    destruct second as [one one_kind | | | | | | | | | | | | |]; try discriminate next_reads.
    match type of next_reads with (if ?all then _ else _) = _ => destruct all eqn:reads; [| discriminate next_reads] end.
    injection next_reads as counted_is kind_is. subst counted counted_kind. read_booleans. subst one_kind sum_kind.
    destruct (ident_eq target counter) as [target_is |]; [subst target | discriminate].
    match goal with is_one : Int.eq one Int.one = true |- _ => apply Int.same_if_eq in is_one; subst one end.
    assert (value_after : le'!counter = Some value).
    { rewrite unchanged; [exact value_is |]. intros present. apply kept, in_or_app. right. exact present. }
    apply set_ends. intros sum evaluated.
    destruct (binary_value _ _ _ _ _ _ _ _ _ evaluated) as [first [second [first_is [second_is added]]]].
    apply temporary_value in first_is. apply constant_value in second_is. subst second.
    assert (first = value) by congruence. subst first. simpl typeof in added.
    pose proof (one_more _ _ _ _ _ form added room) as next_number.
    exists (left_to_count (PTree.set counter sum le')). split.
    - subst left. unfold left_to_count. rewrite PTree.gss, value_is. lia.
    - split; [| auto]. eapply quiet_chain; [exact so_far |]. split; [| exact fewer].
      intros id other. rewrite PTree.gso by (intros is_counter; apply other, included, in_or_app; right; simpl; auto).
      apply unchanged. intros present. apply other, included, in_or_app. left. apply in_or_app. right. exact present. }
  assert (inside : forall le' m', quiet (written rest) le m le' m' -> quiet ids le0 m0 le' m').
  { intros le' m' silent. eapply quiet_chain; [exact so_far |]. eapply quiet_more; [exact silent |].
    intros id present. apply included, in_or_app. left. apply in_or_app. right. exact present. }
  assert (shown_after : (is_zero counter le -> shown) -> shown) by tauto.
  apply sequence_ends. apply guard_ends with (1 := guard_reads); simpl.
  - intros value value_is form [_ [_ [limit [_ [_ [_ below]]]]]].
    eapply weaker_ways_out; [apply rest_ends; exact so_far | | | |]; simpl.
    + intros le' m' [silent shows]. eapply again; try eassumption; [lia | auto].
    + intros le' m' [silent shows]. auto.
    + intros le' m' [silent shows]. eapply again; try eassumption; [lia | auto].
    + intros m' [[returned fewer] shows]. split; [| auto]. split; [exact returned |].
      eapply permissions_chain; [exact (proj2 so_far) | exact fewer].
  - intros stopped. split; [exact so_far |]. destruct turn as [zero | known_now]; [| exact known_now].
    eapply zero_goes_on; eassumption.
Qed.

Lemma counting_loop_ends : forall ge e guard rest next le0 m0 ids,
  counts_up (Ssequence guard rest) next = true -> incl (written (Sloop (Ssequence guard rest) next)) ids ->
  (forall le m, quiet ids le0 m0 le m -> statement_ends ge e rest le m (quiet_ways (written rest) (returning rest) le m)) ->
  forall le m, quiet ids le0 m0 le m ->
  statement_ends ge e (Sloop (Ssequence guard rest) next) le m (quiet_ways ids (returning rest) le0 m0).
Proof.
  intros ge e guard rest next le0 m0 ids counted included rest_ends le m start.
  destruct (adds_one next) as [[counter kind] |] eqn:next_reads;
    [| unfold counts_up in counted; rewrite next_reads in counted; destruct (stays_below guard) as [[? ?] |]; discriminate counted].
  eapply weaker_ways_out; [eapply counting_loop_shows with (shown := True); try eassumption; auto | | | |]; simpl; try tauto.
  intros le' m' so_far. eapply weaker_ways_out; [apply rest_ends; exact so_far | | | |]; simpl; tauto.
Qed.

Lemma incl_left : forall (first second : list ident), incl first (first ++ second).
Proof. intros first second id present. apply in_or_app. auto. Qed.

Lemma incl_right : forall (first second : list ident), incl second (first ++ second).
Proof. intros first second id present. apply in_or_app. auto. Qed.

Lemma quiet_ways_more : forall ge e s ids more may_return still_may le m,
  statement_ends ge e s le m (quiet_ways ids may_return le m) -> incl ids more -> (may_return = true -> still_may = true) ->
  statement_ends ge e s le m (quiet_ways more still_may le m).
Proof.
  intros ge e s ids more may_return still_may le m ended included weaker.
  eapply weaker_ways_out; [exact ended | | | |]; simpl; intros; try (eapply quiet_more; eassumption). tauto.
Qed.

(* When the first statement is quiet, what follows starts from what it leaves. *)
Lemma quiet_sequence : forall ge e first second ids may_return le m,
  statement_ends ge e first le m (quiet_ways ids may_return le m) ->
  (forall le' m', quiet ids le m le' m' -> statement_ends ge e second le' m' (quiet_ways ids may_return le' m')) ->
  statement_ends ge e (Ssequence first second) le m (quiet_ways ids may_return le m).
Proof.
  intros ge e first second ids may_return le m first_ends second_ends. apply sequence_ends.
  eapply weaker_ways_out; [exact first_ends | | | |]; simpl; auto.
  intros le' m' between. eapply weaker_ways_out; [apply second_ends; exact between | | | |]; simpl; intros;
    try (eapply quiet_chain; eassumption).
  split; [tauto |]. eapply permissions_chain; [exact (proj2 between) | tauto].
Qed.

Lemma orb_left : forall first second, first = true -> first || second = true.
Proof. intros first second is_true. subst. reflexivity. Qed.

Lemma orb_right : forall first second, second = true -> first || second = true.
Proof. intros first second is_true. subst. apply orb_true_r. Qed.

Definition ends_quietly (ge : genv) (e : env) (known : list known_function) (variables : list ident) (s : statement) : Prop :=
  always_ends known variables s = true -> forall le m, statement_ends ge e s le m (quiet_ways (written s) (returning s) le m).

Theorem always_ends_is_right : forall ge e known variables,
  memsets_are_outside ge -> Forall (is_known_to_end ge) known -> only_declared variables e ->
  forall s, ends_quietly ge e known variables s.
Proof.
  intros ge e known variables memsets known_ends declared s.
  enough (both : ends_quietly ge e known variables s /\
    forall guard rest, s = Ssequence guard rest -> ends_quietly ge e known variables rest) by exact (proj1 both).
  induction s as [| target source | id source | result callee arguments | result instruction types arguments
    | first [first_ends _] second [second_ends _] | condition yes [yes_ends _] no [no_ends _]
    | body [body_ends rest_ends] next _ | | | answer | | |];
    (split; [| intros guard rest shape; try discriminate shape]); try (injection shape as _ rest_is; subst; assumption);
    intros says le m; simpl in says; try discriminate says.
  - apply skip_ends, quiet_from_start.
  - apply assign_ends. intros. split; [intros other _; reflexivity |]. eapply assign_gives_no_permission; eassumption.
  - apply set_ends. intros value _. exact (quiet_result (Some id) le m value m (permissions_kept m)).
  - eapply known_call_ends; eassumption.
  - apply builtin_ends. intros. apply quiet_result. assumption.
  - apply andb_prop in says. destruct says as [first_says second_says]. apply quiet_sequence.
    + eapply quiet_ways_more; [apply first_ends; exact first_says | apply incl_left | apply orb_left].
    + intros le' m' _. eapply quiet_ways_more; [apply second_ends; exact second_says | apply incl_right | apply orb_right].
  - apply andb_prop in says. destruct says as [yes_says no_says]. apply if_ends. intros value is_true _ _. destruct is_true.
    + eapply quiet_ways_more; [apply yes_ends; exact yes_says | apply incl_left | apply orb_left].
    + eapply quiet_ways_more; [apply no_ends; exact no_says | apply incl_right | apply orb_right].
  - apply andb_prop in says. destruct says as [counted body_says].
    destruct body as [| | | | | guard rest | | | | | | | |]; try discriminate counted.
    simpl returning in *. eapply quiet_ways_more with (ids := written (Sloop (Ssequence guard rest) next));
      [apply counting_loop_ends; [exact counted | apply incl_refl | | apply quiet_from_start] | apply incl_refl |
       intros returned; rewrite returned, orb_true_r; reflexivity].
    intros le' m' _. apply (rest_ends guard rest eq_refl). simpl in body_says.
    apply andb_prop in body_says. exact (proj2 body_says).
  - apply break_ends, quiet_from_start.
  - apply continue_ends, quiet_from_start.
  - apply return_ends. intros m' fewer. split; [reflexivity | exact fewer].
Qed.

(* A statement that the checker accepts, then one proved apart. *)
Lemma checked_then : forall ge e known variables first second le m out,
  memsets_are_outside ge -> Forall (is_known_to_end ge) known -> only_declared variables e ->
  always_ends known variables first && negb (returning first) = true ->
  (forall le' m', quiet (written first) le m le' m' -> statement_ends ge e second le' m' out) ->
  (forall le' m', breaks out le' m') -> (forall le' m', continues out le' m') ->
  statement_ends ge e (Ssequence first second) le m out.
Proof.
  intros ge e known variables first second le m out memsets known_ends declared says then_ends break continue.
  apply andb_prop in says. destruct says as [says never]. apply negb_true_iff in never. apply sequence_ends.
  eapply weaker_ways_out; [eapply always_ends_is_right; eassumption | | | |]; simpl; auto.
  intros m' [returned _]. congruence.
Qed.

(* The last statement of a function that shows something: nothing more is asked of it. *)
Lemma checked_last : forall ge e known variables s le m (back : mem -> Prop),
  memsets_are_outside ge -> Forall (is_known_to_end ge) known -> only_declared variables e ->
  always_ends known variables s = true -> (forall last, no_new_permission m last -> back last) ->
  statement_ends ge e s le m
    {| falls := fun _ last => back last; breaks := fun _ _ => True; continues := fun _ _ => True; returns := back |}.
Proof.
  intros ge e known variables s le m back memsets known_ends declared says enough.
  eapply weaker_ways_out; [eapply always_ends_is_right; eassumption | | | |]; simpl; auto.
  - intros le' last [_ fewer]. auto.
  - intros last [_ fewer]. auto.
Qed.

(* ---- Functions ---- *)

Lemma checked_function_ends : forall ge known f accepts,
  memsets_are_outside ge -> Forall (is_known_to_end ge) known ->
  always_ends known (var_names (fn_vars f)) (fn_body f) = true -> function_ends ge (Internal f) accepts anything.
Proof.
  intros ge known f accepts memsets known_ends says. apply function_body_ends.
  intros arguments m e le m' _ _ _ declared back.
  eapply weaker_ways_out; [eapply always_ends_is_right; eassumption | | | |]; simpl; unfold back; intros;
    try exact I; (split; [| exact I]); [apply (proj2 H) | apply (proj2 H)].
Qed.

Lemma outside_is_known : forall ge id name types answer_type convention,
  names ge id (External name types answer_type convention) -> is_known_to_end ge (id, []).
Proof.
  intros ge id name types answer_type convention named. eexists. split; [exact named |].
  intros goal k arguments m call_end _. apply outside_ends; [exact call_end | exact I].
Qed.

(* Functions of a program taken in order, each after those it calls: every one is known to end, or there is no
   answer. *)
Fixpoint end_in_order (program : Clight.program) (known : list known_function) (order : list ident)
  : option (list known_function) :=
  match order with
  | [] => Some known
  | id :: others =>
      match (prog_defmap program)!id with
      | Some (Gfun (Internal f)) =>
          if always_ends known (var_names (fn_vars f)) (fn_body f) then end_in_order program ((id, []) :: known) others
          else None
      | Some (Gfun (External _ _ _ _)) => end_in_order program ((id, []) :: known) others
      | _ => None
      end
  end.

Definition has_functions_of (program : Clight.program) (ge : genv) : Prop :=
  forall id called, (prog_defmap program)!id = Some (Gfun called) -> names ge id called.

Theorem end_in_order_is_right : forall program ge, has_functions_of program ge -> memsets_are_outside ge ->
  forall order known answer, Forall (is_known_to_end ge) known ->
  end_in_order program known order = Some answer -> Forall (is_known_to_end ge) answer.
Proof.
  intros program ge named memsets. induction order as [| id others hypothesis]; simpl; intros known answer known_ends says.
  - injection says as same. subst. exact known_ends.
  - destruct ((prog_defmap program)!id) as [[[f | name types answer_type convention] | variable] |] eqn:defined;
      try discriminate says; apply named in defined.
    + destruct (always_ends known (var_names (fn_vars f)) (fn_body f)) eqn:checked; [| discriminate says].
      eapply hypothesis; [| exact says]. constructor; [| exact known_ends].
      eexists. split; [exact defined |]. eapply checked_function_ends; eassumption.
    + eapply hypothesis; [| exact says]. constructor; [| exact known_ends]. eapply outside_is_known. exact defined.
Qed.
