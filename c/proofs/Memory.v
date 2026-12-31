(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* Bytes in memory: the arrays the functions read and write, cut and joined again; the structures of the
   library that hold bytes and nothing else, read as those bytes; one element of an array taken aside. *)

Require Import VST.floyd.proofauto.
From ShrincsC Require Import library.
From ShrincsProofsC Require Import ProgramLibrary.
Local Open Scope Z_scope.

(* The bytes at an address. *)
Definition bytes_at (memory_share : share) (bytes : list byte) (pointer : val) : mpred :=
  data_at memory_share (tarray tuchar (Zlength bytes)) (map Vubyte bytes) pointer.

(* ---- Cutting and joining ---- *)

Lemma bytes_compatible : forall count block offset,
  0 <= count -> Ptrofs.unsigned offset + count < Ptrofs.modulus ->
  field_compatible (tarray tuchar count) [] (Vptr block offset).
Proof.
  intros count block offset nonnegative inside.
  split3; [exact I | reflexivity | split3]; [| | exact I].
  - unfold size_compatible. simpl sizeof. rewrite Z.max_r, Z.mul_1_l by lia. exact inside.
  - apply align_compatible_rec_Tarray. intros position position_inside.
    eapply align_compatible_rec_by_value; [reflexivity |]. simpl. apply Z.divide_1_l.
Qed.

Lemma bytes_at_app : forall memory_share first second pointer,
  bytes_at memory_share (first ++ second) pointer
  = (bytes_at memory_share first pointer * bytes_at memory_share second (offset_val (Zlength first) pointer))%logic.
Proof.
  intros. unfold bytes_at. rewrite map_app, Zlength_app.
  pose proof (Zlength_nonneg first). pose proof (Zlength_nonneg second).
  apply pred_ext.
  - saturate_local.
    rewrite (split2_data_at_Tarray_app (Zlength first)) by list_solve.
    replace (Zlength first + Zlength second - Zlength first) with (Zlength second) by lia.
    rewrite field_address0_offset by auto with field_compatible.
    simpl nested_field_offset. rewrite Z.add_0_l, Z.mul_1_l. apply derives_refl.
  - saturate_local.
    destruct pointer; try (destruct H1; contradiction).
    destruct H1 as (_ & _ & first_inside & _). destruct H4 as (_ & _ & second_inside & _).
    unfold size_compatible in *. simpl sizeof in *. simpl offset_val in *.
    rewrite !Z.max_r, !Z.mul_1_l in * by lia.
    rewrite <- (Ptrofs.repr_unsigned i), ptrofs_add_repr in second_inside.
    rewrite Ptrofs.unsigned_repr in second_inside by rep_lia.
    assert (whole : field_compatible (tarray tuchar (Zlength first + Zlength second)) [] (Vptr b i))
      by (apply bytes_compatible; lia).
    rewrite (split2_data_at_Tarray_app (Zlength first)) by list_solve.
    replace (Zlength first + Zlength second - Zlength first) with (Zlength second) by lia.
    rewrite field_address0_offset by auto with field_compatible.
    simpl nested_field_offset. rewrite Z.add_0_l, Z.mul_1_l. apply derives_refl.
Qed.

Lemma bytes_at_nil : forall memory_share pointer,
  bytes_at memory_share [] pointer = (!! field_compatible (tarray tuchar 0) [] pointer && emp)%logic.
Proof.
  intros. unfold bytes_at. rewrite Zlength_nil. apply pred_ext.
  - saturate_local. rewrite data_at_zero_array_eq by (reflexivity || auto). entailer!.
  - Intros. rewrite data_at_zero_array_eq by (reflexivity || (destruct H; assumption)). entailer!.
Qed.

(* The bytes before a place, and those after. *)
Lemma bytes_cut_in_two : forall memory_share bytes place pointer, 0 <= place <= Zlength bytes ->
  bytes_at memory_share bytes pointer
  = (bytes_at memory_share (sublist 0 place bytes) pointer
     * bytes_at memory_share (sublist place (Zlength bytes) bytes) (offset_val place pointer))%logic.
Proof.
  intros memory_share bytes place pointer inside.
  assert (cut : bytes = sublist 0 place bytes ++ sublist place (Zlength bytes) bytes) by list_solve.
  assert (before_length : Zlength (sublist 0 place bytes) = place) by list_solve.
  rewrite cut at 1. rewrite bytes_at_app, before_length. reflexivity.
Qed.

(* The bytes before a range, those of the range, and those after it. *)
Lemma bytes_cut_in_three : forall memory_share bytes first last pointer, 0 <= first <= last -> last <= Zlength bytes ->
  bytes_at memory_share bytes pointer
  = (bytes_at memory_share (sublist 0 first bytes) pointer
     * bytes_at memory_share (sublist first last bytes) (offset_val first pointer)
     * bytes_at memory_share (sublist last (Zlength bytes) bytes) (offset_val last pointer))%logic.
Proof.
  intros memory_share bytes first last pointer ordered inside.
  assert (cut : bytes = (sublist 0 first bytes ++ sublist first last bytes) ++ sublist last (Zlength bytes) bytes)
    by list_solve.
  assert (first_length : Zlength (sublist 0 first bytes) = first) by list_solve.
  assert (both_length : Zlength (sublist 0 first bytes ++ sublist first last bytes) = last) by list_solve.
  rewrite cut at 1. rewrite bytes_at_app, both_length, bytes_at_app, first_length. reflexivity.
Qed.

(* The size is written as a number in the promises of the functions. *)
Lemma bytes_of_length : forall memory_share bytes count pointer, Zlength bytes = count ->
  bytes_at memory_share bytes pointer = data_at memory_share (tarray tuchar count) (map Vubyte bytes) pointer.
Proof. intros. subst count. reflexivity. Qed.

(* Bytes to be written over. *)
Lemma bytes_to_overwrite : forall memory_share bytes count pointer, Zlength bytes = count ->
  bytes_at memory_share bytes pointer |-- data_at_ memory_share (tarray tuchar count) pointer.
Proof. intros. subst count. apply data_at_data_at_. Qed.

(* There are fewer bytes than addresses. *)
Lemma bytes_at_bound : forall memory_share bytes pointer,
  bytes_at memory_share bytes pointer |-- !! (Zlength bytes <= Int64.max_unsigned).
Proof.
  intros. unfold bytes_at. saturate_local. apply prop_right.
  destruct pointer; try (destruct H; contradiction).
  destruct H as (_ & _ & inside & _). unfold size_compatible in inside.
  change (sizeof (Tarray tuchar (Zlength bytes) noattr)) with (1 * Z.max 0 (Zlength bytes)) in inside.
  pose proof (Ptrofs.unsigned_range i). change Int64.max_unsigned with (Ptrofs.modulus - 1). lia.
Qed.

(* ---- Structures that hold bytes and nothing else ---- *)

(* Their one field, an array of bytes, starts where they start; any address is aligned for them. *)
Ltac one_field_of_bytes :=
  match goal with |- field_compatible _ _ ?pointer => destruct pointer end;
  match goal with
  | bytes_fit : field_compatible _ [] _ |- _ => destruct bytes_fit as (is_pointer & _ & inside & aligned & _)
  end; try contradiction;
  split3; [exact I | reflexivity | split3];
  [ assumption
  | unfold align_compatible in *; eapply align_compatible_rec_Tstruct; [reflexivity | reflexivity |];
    intros field field_type_here field_place type_is place_is; cbn in type_is, place_is;
    destruct (ident_eq field _bytes); [| discriminate];
    injection type_is as <-; injection place_is as <-; rewrite Z.add_0_r; assumption
  | split; [exact I | left; reflexivity] ].

Ltac structure_and_its_bytes structure compatible :=
  intros; apply pred_ext; saturate_local; unfold_data_at (data_at _ structure _ _); rewrite field_at_data_at';
  simpl nested_field_offset; simpl nested_field_type; rewrite isptr_offset_val_zero by auto with field_compatible;
  entailer!; apply compatible; assumption.

Lemma block_compatible : forall pointer,
  field_compatible (tarray tuchar 64) [] pointer -> field_compatible t_block (DOT _bytes) pointer.
Proof. intros. one_field_of_bytes. Qed.

Lemma block_is_its_bytes : forall memory_share contents pointer,
  data_at memory_share t_block contents pointer = data_at memory_share (tarray tuchar 64) contents pointer.
Proof. structure_and_its_bytes t_block block_compatible. Qed.

Lemma hash_value_compatible : forall pointer,
  field_compatible (tarray tuchar 16) [] pointer -> field_compatible t_hash_value (DOT _bytes) pointer.
Proof. intros. one_field_of_bytes. Qed.

Lemma hash_value_is_its_bytes : forall memory_share contents pointer,
  data_at memory_share t_hash_value contents pointer = data_at memory_share (tarray tuchar 16) contents pointer.
Proof. structure_and_its_bytes t_hash_value hash_value_compatible. Qed.

Lemma address_compatible : forall pointer,
  field_compatible (tarray tuchar 22) [] pointer -> field_compatible t_address (DOT _bytes) pointer.
Proof. intros. one_field_of_bytes. Qed.

Lemma address_is_its_bytes : forall memory_share contents pointer,
  data_at memory_share t_address contents pointer = data_at memory_share (tarray tuchar 22) contents pointer.
Proof. structure_and_its_bytes t_address address_compatible. Qed.

(* ---- Arrays of them ---- *)

Lemma array_compatible : forall element count block offset,
  complete_legal_cosu_type element = true -> (forall place, align_compatible_rec cenv_cs element place) ->
  0 <= count -> Ptrofs.unsigned offset + sizeof element * count < Ptrofs.modulus ->
  field_compatible (tarray element count) [] (Vptr block offset).
Proof.
  intros element count block offset complete aligned nonnegative inside.
  split3; [exact I | exact complete | split3]; [| | exact I].
  - unfold size_compatible. unfold sizeof in *. simpl. rewrite Z.max_r by lia. exact inside.
  - apply align_compatible_rec_Tarray. intros. apply aligned.
Qed.

(* The first element, then the others. *)
Lemma array_cons : forall memory_share element (first : reptype element) others count pointer,
  complete_legal_cosu_type element = true -> (forall place, align_compatible_rec cenv_cs element place) ->
  Zlength others = count ->
  data_at memory_share (tarray element (1 + count)) (first :: others) pointer
  = (data_at memory_share element first pointer
     * data_at memory_share (tarray element count) others (offset_val (sizeof element) pointer))%logic.
Proof.
  intros memory_share element first others count pointer complete aligned others_length.
  assert (nonnegative : 0 <= count) by (subst count; apply Zlength_nonneg).
  pose proof (sizeof_pos element) as size_nonnegative.
  assert (cut : field_compatible (tarray element (1 + count)) [] pointer ->
    data_at memory_share (tarray element (1 + count)) (first :: others) pointer
    = (data_at memory_share element first pointer
       * data_at memory_share (tarray element count) others (offset_val (sizeof element) pointer))%logic).
  { intros fits. change (first :: others) with ([first] ++ others).
    rewrite (split2_data_at_Tarray_app 1); [| reflexivity | lia].
    rewrite (data_at_singleton_array_eq memory_share element first) by reflexivity.
    replace (1 + count - 1) with count by lia.
    rewrite field_address0_offset by auto with field_compatible.
    simpl nested_field_offset. rewrite Z.add_0_l, Z.mul_1_r. reflexivity. }
  apply pred_ext.
  - saturate_local. rewrite cut by assumption. apply derives_refl.
  - saturate_local. rewrite cut; [apply derives_refl |].
    destruct pointer; try (destruct H; contradiction).
    destruct H as (_ & _ & first_inside & _). destruct H1 as (_ & _ & others_inside & _).
    unfold size_compatible in first_inside, others_inside. simpl offset_val in others_inside.
    unfold sizeof in *.
    change (Ctypes.sizeof (Tarray element count noattr)) with (Ctypes.sizeof element * Z.max 0 count) in others_inside.
    rewrite Z.max_r in others_inside by lia.
    rewrite <- (Ptrofs.repr_unsigned i), ptrofs_add_repr in others_inside.
    pose proof (Ptrofs.unsigned_range i).
    rewrite Ptrofs.unsigned_repr in others_inside by (unfold Ptrofs.max_unsigned; lia).
    apply array_compatible; unfold sizeof; [exact complete | exact aligned | lia | lia].
Qed.

Lemma bytes_aligned : forall place, align_compatible_rec cenv_cs tuchar place.
Proof. intros. eapply align_compatible_rec_by_value; [reflexivity | apply Z.divide_1_l]. Qed.

Ltac structure_of_bytes_aligned :=
  intros; eapply align_compatible_rec_Tstruct; [reflexivity | reflexivity |];
  intros field field_type_here field_place type_is place_is; cbn in type_is, place_is;
  destruct (ident_eq field _bytes); [| discriminate];
  injection type_is as <-; apply align_compatible_rec_Tarray; intros; apply bytes_aligned.

Lemma block_aligned : forall place, align_compatible_rec cenv_cs t_block place.
Proof. structure_of_bytes_aligned. Qed.

Lemma hash_value_aligned : forall place, align_compatible_rec cenv_cs t_hash_value place.
Proof. structure_of_bytes_aligned. Qed.

Lemma empty_array_is_no_byte : forall memory_share element pointer,
  complete_legal_cosu_type element = true -> (forall place, align_compatible_rec cenv_cs element place) ->
  data_at memory_share (tarray element 0) (@nil (reptype element)) pointer = bytes_at memory_share [] pointer.
Proof.
  intros memory_share element pointer complete aligned.
  rewrite bytes_at_nil. apply pred_ext.
  - assert_PROP (field_compatible (tarray element 0) [] pointer) as fits by entailer!.
    rewrite data_at_zero_array_eq by (reflexivity || (destruct fits; assumption)).
    entailer!. destruct pointer; try (destruct fits; contradiction).
    destruct fits as (_ & _ & inside & _). unfold size_compatible in inside.
    change (sizeof (tarray element 0)) with (sizeof element * 0) in inside.
    apply bytes_compatible; lia.
  - Intros. rewrite data_at_zero_array_eq by (reflexivity || (destruct H; assumption)). entailer!.
Qed.

Ltac array_and_its_bytes structure_aligned structure_is_its_bytes :=
  let first := fresh "first" in let others := fresh "others" in let induction_hypothesis := fresh in
  let sizes := fresh in let first_size := fresh in let others_sizes := fresh in
  match goal with |- context [data_at ?memory_share (tarray ?structure (Zlength ?elements)) _ _] =>
    induction elements as [| first others induction_hypothesis] end;
  intros pointer sizes;
  [ apply empty_array_is_no_byte; [reflexivity | exact structure_aligned]
  | inversion sizes as [| ? ? first_size others_sizes]; subst;
    rewrite Zlength_cons; unfold Z.succ; rewrite (Z.add_comm (Zlength others) 1);
    cbn [map concat]; rewrite array_cons, bytes_at_app, structure_is_its_bytes, induction_hypothesis, first_size
      by (reflexivity || exact structure_aligned || (rewrite Zlength_map; reflexivity) || assumption);
    unfold bytes_at at 2; rewrite first_size; reflexivity ].

Lemma blocks_are_their_bytes : forall memory_share (blocks : list (list byte)) pointer,
  Forall (fun block => Zlength block = 64) blocks ->
  data_at memory_share (tarray t_block (Zlength blocks)) (map (map Vubyte) blocks) pointer
  = bytes_at memory_share (concat blocks) pointer.
Proof. intros memory_share blocks. array_and_its_bytes block_aligned block_is_its_bytes. Qed.

Lemma hash_values_are_their_bytes : forall memory_share (values : list (list byte)) pointer,
  Forall (fun value => Zlength value = 16) values ->
  data_at memory_share (tarray t_hash_value (Zlength values)) (map (map Vubyte) values) pointer
  = bytes_at memory_share (concat values) pointer.
Proof. intros memory_share values. array_and_its_bytes hash_value_aligned hash_value_is_its_bytes. Qed.

(* ---- One element of an array, aside ---- *)

(* Facts about lists, for any elements: list_solve gets lost in the values of a C type. *)
Lemma element_put_back : forall (element : Type) (default : Inhabitant element) (contents : list element) index,
  0 <= index < Zlength contents -> upd_Znth index contents (Znth index contents) = contents.
Proof. intros. list_solve. Qed.

Lemma list_cut_at_an_element : forall (element : Type) (default : Inhabitant element) (contents : list element)
    count index given,
  0 <= index < count -> Zlength contents = count ->
  let changed := upd_Znth index contents given in
  count <= Zlength changed /\ changed = sublist 0 count changed /\
  sublist 0 index contents = sublist 0 index changed /\ [given] = sublist index (index + 1) changed /\
  sublist (index + 1) count contents = sublist (index + 1) count changed.
Proof. intros. subst changed. repeat split; list_solve. Qed.

Lemma array_cut_at_an_element : forall memory_share element count index (contents : list (reptype element)) given pointer,
  naturally_aligned element -> 0 <= index < count -> Zlength contents = count ->
  field_compatible (tarray element count) [] pointer ->
  data_at memory_share (tarray element count) (upd_Znth index contents given) pointer
  = (data_at memory_share (tarray element index) (sublist 0 index contents) pointer
     * data_at memory_share element given (offset_val (sizeof element * index) pointer)
     * data_at memory_share (tarray element (count - (index + 1))) (sublist (index + 1) count contents)
         (field_address0 (tarray element count) (SUB (index + 1)) pointer))%logic.
Proof.
  intros memory_share element count index contents given pointer aligned inside contents_length fits.
  destruct (list_cut_at_an_element _ _ contents count index given inside contents_length)
    as (long_enough & whole & before & middle & after).
  rewrite (split3_data_at_Tarray memory_share element count index (index + 1) _ (upd_Znth index contents given)
    (sublist 0 index contents) [given] (sublist (index + 1) count contents)) by (assumption || lia).
  replace (index + 1 - index) with 1 by lia.
  rewrite (data_at_singleton_array_eq memory_share element given) by reflexivity.
  rewrite (field_address0_offset (tarray element count) (SUB index)) by auto with field_compatible.
  simpl nested_field_offset. rewrite Z.add_0_l. reflexivity.
Qed.

(* What was set aside, given back with another value. *)
Lemma given_back : forall (value : Type) (aside whole : value -> mpred) given,
  aside given * (ALL other : value, aside other -* whole other) |-- whole given.
Proof.
  intros. rewrite sepcon_comm. apply wand_sepcon_adjoint. apply (allp_left _ given). apply derives_refl.
Qed.

Lemma two_given_back : forall (value : Type) (aside_1 aside_2 : value -> mpred) (whole : value -> value -> mpred)
    given_1 given_2,
  aside_1 given_1 * aside_2 given_2
    * (ALL other_1 : value, ALL other_2 : value, aside_1 other_1 * aside_2 other_2 -* whole other_1 other_2)
  |-- whole given_1 given_2.
Proof.
  intros. rewrite sepcon_comm. apply wand_sepcon_adjoint.
  apply (allp_left _ given_1). apply (allp_left _ given_2). apply derives_refl.
Qed.

(* The element at `index`, and what is left: given back another element, it is the array with it. *)
Lemma array_element_aside : forall memory_share element count index (contents : list (reptype element)) pointer,
  naturally_aligned element -> 0 <= index < count -> Zlength contents = count ->
  data_at memory_share (tarray element count) contents pointer
  |-- (data_at memory_share element (Znth index contents) (offset_val (sizeof element * index) pointer)
       * (ALL given : reptype element,
            data_at memory_share element given (offset_val (sizeof element * index) pointer)
            -* data_at memory_share (tarray element count) (upd_Znth index contents given) pointer))%logic.
Proof.
  intros memory_share element count index contents pointer aligned inside contents_length.
  assert_PROP (field_compatible (tarray element count) [] pointer) as fits by entailer!.
  pose proof (element_put_back _ _ contents index ltac:(lia)) as unchanged. symmetry in unchanged.
  rewrite unchanged at 1.
  rewrite array_cut_at_an_element by assumption.
  cancel. apply allp_right. intros given. apply -> wand_sepcon_adjoint.
  rewrite array_cut_at_an_element by assumption. cancel.
Qed.

Lemma second_of_two_elements : forall (element : Type) (default : Inhabitant element) (contents : list element)
    count index first second,
  0 <= index -> index + 1 < count -> Zlength contents = count ->
  let after := sublist (index + 1) count contents in
  Zlength after = count - (index + 1) /\ Znth 0 after = Znth (index + 1) contents /\
  sublist 0 index (upd_Znth (index + 1) contents second) = sublist 0 index contents /\
  sublist (index + 1) count (upd_Znth (index + 1) contents second) = upd_Znth 0 after second /\
  upd_Znth index (upd_Znth (index + 1) contents second) first
    = upd_Znth (index + 1) (upd_Znth index contents first) second.
Proof. intros. subst after. repeat split; list_solve. Qed.

(* Two elements in a row, for the compression of two blocks at once. *)
Lemma array_two_elements_aside : forall memory_share element count index (contents : list (reptype element)) pointer,
  naturally_aligned element -> 0 <= index -> index + 1 < count -> Zlength contents = count ->
  data_at memory_share (tarray element count) contents pointer
  |-- (data_at memory_share element (Znth index contents) (offset_val (sizeof element * index) pointer)
       * data_at memory_share element (Znth (index + 1) contents) (offset_val (sizeof element * (index + 1)) pointer)
       * (ALL first : reptype element, ALL second : reptype element,
            data_at memory_share element first (offset_val (sizeof element * index) pointer)
            * data_at memory_share element second (offset_val (sizeof element * (index + 1)) pointer)
            -* data_at memory_share (tarray element count) (upd_Znth (index + 1) (upd_Znth index contents first) second)
                 pointer))%logic.
Proof.
  intros memory_share element count index contents pointer aligned nonnegative inside contents_length.
  assert_PROP (field_compatible (tarray element count) [] pointer) as fits by entailer!.
  assert (after_place : offset_val (sizeof element * 0) (field_address0 (tarray element count) (SUB (index + 1)) pointer)
    = offset_val (sizeof element * (index + 1)) pointer).
  { rewrite field_address0_offset by auto with field_compatible. rewrite offset_offset_val.
    simpl nested_field_offset. f_equal. lia. }
  pose proof (element_put_back _ _ contents index ltac:(lia)) as unchanged. symmetry in unchanged.
  rewrite unchanged at 1.
  rewrite array_cut_at_an_element by (assumption || lia).
  pose proof (second_of_two_elements _ _ contents count index (Znth index contents) (Znth index contents)
    nonnegative inside contents_length) as list_facts. cbv zeta in list_facts.
  destruct list_facts as (after_length & after_first & _).
  sep_apply (array_element_aside memory_share element (count - (index + 1)) 0 (sublist (index + 1) count contents)
    (field_address0 (tarray element count) (SUB (index + 1)) pointer) aligned ltac:(lia) after_length).
  rewrite after_place, after_first.
  cancel. apply allp_right. intros first. apply allp_right. intros second.
  apply -> wand_sepcon_adjoint.
  destruct (second_of_two_elements _ _ contents count index first second nonnegative inside contents_length)
    as (_ & _ & same_before & same_after & same_list).
  rewrite <- same_list, array_cut_at_an_element, same_before, same_after
    by (assumption || lia || (rewrite Zlength_upd_Znth; assumption)).
  sep_apply (given_back _ (fun given => data_at memory_share element given (offset_val (sizeof element * (index + 1)) pointer))
    (fun given => data_at memory_share (tarray element (count - (index + 1)))
      (upd_Znth 0 (sublist (index + 1) count contents) given)
      (field_address0 (tarray element count) (SUB (index + 1)) pointer)) second).
  cancel.
Qed.

(* What was aside goes back, with the value it has now: the array is `whole`. *)
Lemma element_given_back : forall memory_share element count index (contents whole : list (reptype element)) pointer
    (given : reptype element),
  upd_Znth index contents given = whole ->
  data_at memory_share element given (offset_val (sizeof element * index) pointer)
  * (ALL other : reptype element,
       data_at memory_share element other (offset_val (sizeof element * index) pointer)
       -* data_at memory_share (tarray element count) (upd_Znth index contents other) pointer)
  |-- data_at memory_share (tarray element count) whole pointer.
Proof.
  intros. subst whole. apply (given_back _
    (fun given => data_at memory_share element given (offset_val (sizeof element * index) pointer))
    (fun given => data_at memory_share (tarray element count) (upd_Znth index contents given) pointer)).
Qed.

Lemma two_elements_given_back : forall memory_share element count index (contents whole : list (reptype element))
    pointer (given_1 given_2 : reptype element),
  upd_Znth (index + 1) (upd_Znth index contents given_1) given_2 = whole ->
  data_at memory_share element given_1 (offset_val (sizeof element * index) pointer)
  * data_at memory_share element given_2 (offset_val (sizeof element * (index + 1)) pointer)
  * (ALL first : reptype element, ALL second : reptype element,
       data_at memory_share element first (offset_val (sizeof element * index) pointer)
       * data_at memory_share element second (offset_val (sizeof element * (index + 1)) pointer)
       -* data_at memory_share (tarray element count) (upd_Znth (index + 1) (upd_Znth index contents first) second)
            pointer)
  |-- data_at memory_share (tarray element count) whole pointer.
Proof.
  intros. subst whole. apply (two_given_back _
    (fun given => data_at memory_share element given (offset_val (sizeof element * index) pointer))
    (fun given => data_at memory_share element given (offset_val (sizeof element * (index + 1)) pointer))
    (fun given_1 given_2 => data_at memory_share (tarray element count)
      (upd_Znth (index + 1) (upd_Znth index contents given_1) given_2) pointer)).
Qed.

(* The values a function reads in an array, written back unchanged. *)
Lemma two_elements_put_back : forall (element : Type) (default : Inhabitant element) (contents : list element) index,
  0 <= index -> index + 1 < Zlength contents ->
  upd_Znth (index + 1) (upd_Znth index contents (Znth index contents)) (Znth (index + 1) contents) = contents.
Proof. intros. list_solve. Qed.
