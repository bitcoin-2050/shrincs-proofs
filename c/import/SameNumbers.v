(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* Lean's natural numbers, Booleans and lists as Rocq reads them, against those of Rocq: each function that the
   specification uses gives the same result on both sides. *)

From Stdlib Require Import List Arith Lia Bool.
Require Import ImportSpecification.
Import ListNotations.

(* ---- The same data ---- *)

Fixpoint number (value : Lean.Nat) : nat :=
  match value with Lean.Nat_zero => O | Lean.Nat_succ before => S (number before) end.
Fixpoint lean_number (value : nat) : Lean.Nat :=
  match value with O => Lean.Nat_zero | S before => Lean.Nat_succ (lean_number before) end.

Definition truth (value : Bool) : bool := match value with Bool_false => false | Bool_true => true end.

Fixpoint list_of {source target : Type} (convert : source -> target) (elements : List_inst1 source) : list target :=
  match elements with
  | List_nil_inst1 _ => []
  | List_cons_inst1 _ first others => convert first :: list_of convert others
  end.
Fixpoint lean_list {source target : Type} (convert : source -> target) (elements : list source) : List_inst1 target :=
  match elements with
  | [] => List_nil_inst1 _
  | first :: others => List_cons_inst1 _ (convert first) (lean_list convert others)
  end.

Abbreviation numbers := (list_of number).
Abbreviation lean_numbers := (lean_list lean_number).

Lemma number_of_lean_number : forall value, number (lean_number value) = value.
Proof. induction value as [| before same]; [reflexivity |]. cbn. rewrite same. reflexivity. Qed.

Lemma numbers_of_lean_numbers : forall values, numbers (lean_numbers values) = values.
Proof.
  induction values as [| first others same]; [reflexivity |]. cbn. rewrite number_of_lean_number, same. reflexivity.
Qed.

Lemma lean_number_of_number : forall value, lean_number (number value) = value.
Proof. induction value as [| before same]; [reflexivity |]. cbn. rewrite same. reflexivity. Qed.

Lemma number_injective : forall x y, number x = number y -> x = y.
Proof. intros x y same. rewrite <- (lean_number_of_number x), same. apply lean_number_of_number. Qed.

(* ---- Arithmetic ---- *)

Lemma same_add : forall x y, number (Nat_add x y) = number x + number y.
Proof.
  intros x y. induction y as [| y same]; [cbn; lia |].
  change (Nat_add x (Lean.Nat_succ y)) with (Lean.Nat_succ (Nat_add x y)). cbn [number]. lia.
Qed.

Lemma same_mul : forall x y, number (Nat_mul x y) = number x * number y.
Proof.
  intros x y. induction y as [| y same]; [cbn; lia |].
  change (Nat_mul x (Lean.Nat_succ y)) with (Nat_add (Nat_mul x y) x). rewrite same_add. cbn [number]. lia.
Qed.

Lemma same_pow : forall x y, number (Nat_pow x y) = number x ^ number y.
Proof.
  intros x y. induction y as [| y same]; [reflexivity |].
  change (Nat_pow x (Lean.Nat_succ y)) with (Nat_mul (Nat_pow x y) x).
  rewrite same_mul, same. cbn [number]. rewrite Nat.pow_succ_r'. lia.
Qed.

Lemma same_pred : forall x, number (Nat_pred x) = pred (number x).
Proof. destruct x; reflexivity. Qed.

Lemma same_sub : forall x y, number (Nat_sub x y) = number x - number y.
Proof.
  intros x y. induction y as [| y same]; [cbn; lia |].
  change (Nat_sub x (Lean.Nat_succ y)) with (Nat_pred (Nat_sub x y)).
  rewrite same_pred, same. cbn [number]. lia.
Qed.

Lemma same_ble : forall x y, truth (Nat_ble x y) = (number x <=? number y).
Proof. induction x as [| x same]; destruct y as [| y]; try reflexivity. exact (same y). Qed.

Lemma same_beq : forall x y, truth (Nat_beq x y) = (number x =? number y).
Proof. induction x as [| x same]; destruct y as [| y]; try reflexivity. exact (same y). Qed.

(* A choice on a decidable statement is a choice on its Boolean. *)
Lemma dite_is : forall (result : Type) statement (decidable : Decidable statement) yes no value,
  (truth (Decidable_decide _ decidable) = true -> forall proof, yes proof = value) ->
  (truth (Decidable_decide _ decidable) = false -> forall proof, no proof = value) ->
  dite result statement decidable yes no = value.
Proof.
  intros result statement decidable yes no value when_true when_false. destruct decidable as [decided reflects].
  destruct decided; cbn in *; [apply when_false | apply when_true]; reflexivity.
Qed.

Lemma decided_le : forall x y, truth (Decidable_decide _ (Nat_decLe x y)) = (number x <=? number y).
Proof. intros. exact (same_ble x y). Qed.

Lemma one_step_back : forall x y, y <= x -> 0 < y -> x / y = (x - y) / y + 1.
Proof.
  intros x y enough some. replace x with (x - y + 1 * y) at 1 by lia. rewrite Nat.div_add by lia. reflexivity.
Qed.

Lemma same_remainder : forall x y, y <= x -> 0 < y -> x mod y = (x - y) mod y.
Proof.
  intros x y enough some. replace x with (x - y + 1 * y) at 1 by lia. apply Nat.Div0.mod_add.
Qed.

Lemma division_with_fuel : forall y positive fuel x enough, number x < number fuel -> 0 < number y ->
  number (Nat_div_go y positive fuel x enough) = number x / number y.
Proof.
  intros y positive fuel. induction fuel as [| fuel same]; intros x enough small some; [cbn in small; lia |].
  change (Nat_div_go y positive (Lean.Nat_succ fuel) x enough) with
    (dite Lean.Nat (LE_le_inst1 Lean.Nat instLENat y x) (Nat_decLe y x)
      (fun h => Nat_add (Nat_div_go y positive fuel (Nat_sub x y) (Nat_div_rec_fuel_lemma x y fuel positive h enough))
        (Lean.Nat_succ Lean.Nat_zero)) (fun _ => Lean.Nat_zero)).
  cbn [number] in small. destruct (Nat.leb_spec (number y) (number x)) as [fits | too_large].
  - transitivity (number (lean_number (number x / number y))); [f_equal | apply number_of_lean_number].
    apply dite_is; [| rewrite decided_le; intros refused; apply Nat.leb_gt in refused; lia].
    intros _ proof. apply number_injective. rewrite number_of_lean_number, same_add, same by (rewrite ?same_sub; lia).
    rewrite same_sub, (one_step_back (number x) (number y)) by assumption. reflexivity.
  - rewrite Nat.div_small by assumption. change 0 with (number Lean.Nat_zero) at 1. f_equal.
    apply dite_is; [rewrite decided_le; intros accepted; apply Nat.leb_le in accepted; lia | reflexivity].
Qed.

Lemma same_div : forall x y, number (Nat_div x y) = number x / number y.
Proof.
  intros x y. destruct (Nat.eq_dec (number y) 0) as [none | some].
  - rewrite none. cbn [Nat.div]. change 0 with (number Lean.Nat_zero) at 1. f_equal. unfold Nat_div. apply dite_is.
    + intros positive. change (truth (Nat_ble (Lean.Nat_succ Lean.Nat_zero) y) = true) in positive.
      rewrite same_ble in positive. apply Nat.leb_le in positive. cbn [number] in positive. lia.
    + reflexivity.
  - transitivity (number (lean_number (number x / number y))); [f_equal | apply number_of_lean_number].
    unfold Nat_div. apply dite_is.
    + intros _ proof. apply number_injective. rewrite number_of_lean_number. apply division_with_fuel; [cbn; lia | lia].
    + intros refused. change (truth (Nat_ble (Lean.Nat_succ Lean.Nat_zero) y) = false) in refused.
      rewrite same_ble in refused. apply Nat.leb_gt in refused. cbn [number] in refused. lia.
Qed.

Lemma remainder_with_fuel : forall y positive fuel x enough, number x < number fuel -> 0 < number y ->
  number (Nat_modCore_go y positive fuel x enough) = number x mod number y.
Proof.
  intros y positive fuel. induction fuel as [| fuel same]; intros x enough small some; [cbn in small; lia |].
  change (Nat_modCore_go y positive (Lean.Nat_succ fuel) x enough) with
    (dite Lean.Nat (LE_le_inst1 Lean.Nat instLENat y x) (Nat_decLe y x)
      (fun h => Nat_modCore_go y positive fuel (Nat_sub x y) (Nat_div_rec_fuel_lemma x y fuel positive h enough))
      (fun _ => x)).
  cbn [number] in small. destruct (Nat.leb_spec (number y) (number x)) as [fits | too_large].
  - transitivity (number (lean_number (number x mod number y))); [f_equal | apply number_of_lean_number].
    apply dite_is; [| rewrite decided_le; intros refused; apply Nat.leb_gt in refused; lia].
    intros _ proof. apply number_injective. rewrite number_of_lean_number, same by (rewrite ?same_sub; lia).
    rewrite same_sub. symmetry. apply same_remainder; assumption.
  - rewrite Nat.mod_small by assumption. f_equal.
    apply dite_is; [rewrite decided_le; intros accepted; apply Nat.leb_le in accepted; lia | reflexivity].
Qed.

Lemma same_mod_by_subtraction : forall x y, 0 < number y -> number (Nat_modCore x y) = number x mod number y.
Proof.
  intros x y some. transitivity (number (lean_number (number x mod number y))); [f_equal | apply number_of_lean_number].
  unfold Nat_modCore. apply dite_is.
  - intros _ proof. apply number_injective. rewrite number_of_lean_number. apply remainder_with_fuel; [cbn; lia | lia].
  - intros refused. change (truth (Nat_ble (Lean.Nat_succ Lean.Nat_zero) y) = false) in refused.
    rewrite same_ble in refused. apply Nat.leb_gt in refused. cbn [number] in refused. lia.
Qed.

Lemma same_mod : forall x y, 0 < number y -> number (Nat_mod x y) = number x mod number y.
Proof.
  intros x y some. destruct x as [| x]; [cbn [number]; rewrite Nat.Div0.mod_0_l; reflexivity |].
  change (Nat_mod (Lean.Nat_succ x) y) with (dite Lean.Nat (LE_le_inst1 Lean.Nat instLENat y (Lean.Nat_succ x))
    (Nat_decLe y (Lean.Nat_succ x)) (fun _ => Nat_modCore (Lean.Nat_succ x) y) (fun _ => Lean.Nat_succ x)).
  destruct (Nat.leb_spec (number y) (number (Lean.Nat_succ x))) as [fits | too_large].
  - rewrite <- same_mod_by_subtraction by assumption. f_equal.
    apply dite_is; [reflexivity | rewrite decided_le; intros refused; apply Nat.leb_gt in refused; lia].
  - rewrite Nat.mod_small by assumption. f_equal.
    apply dite_is; [rewrite decided_le; intros accepted; apply Nat.leb_le in accepted; lia | reflexivity].
Qed.

(* ---- Lists ---- *)

Lemma same_append : forall (source target : Type) (convert : source -> target) first second,
  list_of convert (List_append_inst1 _ first second) = list_of convert first ++ list_of convert second.
Proof.
  intros source target convert first second. induction first as [| head tail same]; [reflexivity |]. cbn [list_of app].
  rewrite <- same. reflexivity.
Qed.

Lemma same_length : forall (source target : Type) (convert : source -> target) elements, number (List_length_inst1 _
    elements) = length (list_of convert elements).
Proof.
  intros source target convert. induction elements as [| head tail same]; [reflexivity |]. cbn [list_of length].
  rewrite <- same. reflexivity.
Qed.

Lemma same_take : forall (source target : Type) (convert : source -> target) count elements,
  list_of convert (List_take_inst1 _ count elements) = firstn (number count) (list_of convert elements).
Proof.
  intros source target convert. induction count as [| count same]; intros [| head tail]; try reflexivity.
  cbn [number list_of firstn].
  rewrite <- same. reflexivity.
Qed.

Lemma same_drop : forall (source target : Type) (convert : source -> target) count elements,
  list_of convert (List_drop_inst1 _ count elements) = skipn (number count) (list_of convert elements).
Proof.
  intros source target convert. induction count as [| count same]; intros [| head tail]; try reflexivity.
  cbn [number list_of skipn].
  rewrite <- same. reflexivity.
Qed.

Lemma same_replicate : forall (source target : Type) (convert : source -> target) count element,
  list_of convert (List_replicate_inst1 _ count element) = repeat (convert element) (number count).
Proof.
  intros source target convert count element. induction count as [| count same]; [reflexivity |]. cbn [number repeat].
  rewrite <- same. reflexivity.
Qed.

Lemma same_reverse_onto : forall (source target : Type) (convert : source -> target) elements reversed,
  list_of convert (List_reverseAux_inst1 _ elements reversed) = rev_append (list_of convert elements) (list_of convert
    reversed).
Proof.
  intros source target convert. induction elements as [| head tail same]; intros reversed; [reflexivity |].
  cbn [list_of rev_append]. exact (same (List_cons_inst1 _ head reversed)).
Qed.

Lemma same_reverse : forall (source target : Type) (convert : source -> target) elements, list_of convert
    (List_reverse_inst1 _ elements) = rev (list_of convert elements).
Proof. intros. rewrite rev_alt. apply (same_reverse_onto source target convert elements (List_nil_inst1 _)). Qed.

Lemma same_flatten : forall (source target : Type) (convert : source -> target) lists, list_of convert
    (List_flatten_inst1 _ lists) = concat (list_of (list_of convert) lists).
Proof.
  intros source target convert. induction lists as [| head tail same]; [reflexivity |]. cbn [list_of concat].
  rewrite <- same.
  exact (same_append source target convert head (List_flatten_inst1 _ tail)).
Qed.

(* A function applied to each element: the same function on both sides, for the elements there are. *)
Lemma same_map : forall (source target source' target' : Type) (convert : source -> source') (convert' : target ->
    target')
    function function' elements,
  (forall element, convert' (function element) = function' (convert element)) ->
  list_of convert' (List_map_inst3 _ _ function elements) = map function' (list_of convert elements).
Proof.
  intros source target source' target' convert convert' function function' elements same_function.
  induction elements as [| head tail same]; [reflexivity |]. cbn [list_of map]. rewrite <- same_function, <- same.
  reflexivity.
Qed.

Lemma same_foldl : forall (state source state' source' : Type) (convert_state : state -> state') (convert : source ->
    source')
    function function' elements start,
  (forall held element, convert_state (function held element) = function' (convert_state held) (convert element)) ->
  convert_state (List_foldl_inst3 _ _ function start elements)
  = fold_left function' (list_of convert elements) (convert_state start).
Proof.
  intros state source state' source' convert_state convert function function' elements start same_function.
  revert start.
  induction elements as [| head tail same]; intros start; [reflexivity |]. cbn [list_of fold_left].
  rewrite <- same_function. exact (same (function start head)).
Qed.

Lemma range_onto : forall count after,
  numbers (List_range_loop count after) = seq 0 (number count) ++ numbers after.
Proof.
  induction count as [| count same]; intros after; [reflexivity |].
  change (List_range_loop (Lean.Nat_succ count) after) with (List_range_loop count (List_cons_inst1 _ count after)).
  rewrite same. cbn [number list_of]. rewrite seq_S, <- app_assoc. reflexivity.
Qed.

Lemma same_range : forall count, numbers (List_range count) = seq 0 (number count).
Proof. intros. unfold List_range. rewrite range_onto. apply app_nil_r. Qed.
