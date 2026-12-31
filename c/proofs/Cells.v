(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* Cells of one byte, written or not: an array a function fills piece by piece is cut into the pieces it gives
   to others, and joined again. *)

Require Import VST.floyd.proofauto.
From ShrincsC Require Import library.
From ShrincsProofsC Require Import ProgramLibrary Memory.
Local Open Scope Z_scope.

Lemma cells_app : forall memory_share (first second : list val) first_count count pointer,
  Zlength first = first_count -> Zlength second = count - first_count ->
  data_at memory_share (tarray tuchar count) (first ++ second) pointer
  = (data_at memory_share (tarray tuchar first_count) first pointer
     * data_at memory_share (tarray tuchar (count - first_count)) second (offset_val first_count pointer))%logic.
Proof.
  intros memory_share first second first_count count pointer first_length second_length.
  assert (count_is : count = Zlength first + Zlength second) by lia. clear second_length. subst first_count count.
  replace (Zlength first + Zlength second - Zlength first) with (Zlength second) by lia.
  pose proof (Zlength_nonneg first). pose proof (Zlength_nonneg second).
  apply pred_ext.
  - saturate_local.
    rewrite (split2_data_at_Tarray_app (Zlength first)) by (reflexivity || (symmetry; apply Z.add_simpl_l)).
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
    rewrite (split2_data_at_Tarray_app (Zlength first)) by (reflexivity || (symmetry; apply Z.add_simpl_l)).
    replace (Zlength first + Zlength second - Zlength first) with (Zlength second) by lia.
    rewrite field_address0_offset by auto with field_compatible.
    simpl nested_field_offset. rewrite Z.add_0_l, Z.mul_1_l. apply derives_refl.
Qed.

(* Cells not written, then others not written. *)
Lemma empty_cells_cut : forall memory_share first_count count pointer, 0 <= first_count <= count ->
  data_at_ memory_share (tarray tuchar count) pointer
  = (data_at_ memory_share (tarray tuchar first_count) pointer
     * data_at_ memory_share (tarray tuchar (count - first_count)) (offset_val first_count pointer))%logic.
Proof.
  intros memory_share first_count count pointer inside.
  change (data_at_ memory_share (tarray tuchar count) pointer)
    with (data_at memory_share (tarray tuchar count) (Zrepeat Vundef count) pointer).
  replace (Zrepeat Vundef count) with (Zrepeat Vundef first_count ++ Zrepeat Vundef (count - first_count))
    by (rewrite Zrepeat_app by lia; f_equal; lia).
  assert (first_length : Zlength (Zrepeat Vundef first_count) = first_count) by (rewrite Zlength_Zrepeat; lia).
  assert (second_length : Zlength (Zrepeat Vundef (count - first_count)) = count - first_count)
    by (rewrite Zlength_Zrepeat; lia).
  exact (cells_app memory_share _ _ first_count count pointer first_length second_length).
Qed.

(* Written bytes, then cells not written: the bytes joined to more of them. *)
Lemma bytes_then_cells : forall memory_share bytes first_count count pointer, Zlength bytes = first_count ->
  first_count <= count ->
  data_at memory_share (tarray tuchar count) (map Vubyte bytes ++ Zrepeat Vundef (count - first_count)) pointer
  = (bytes_at memory_share bytes pointer
     * data_at_ memory_share (tarray tuchar (count - first_count)) (offset_val first_count pointer))%logic.
Proof.
  intros memory_share bytes first_count count pointer bytes_length inside.
  assert (written_length : Zlength (map Vubyte bytes) = first_count) by (rewrite Zlength_map; exact bytes_length).
  assert (empty_length : Zlength (Zrepeat Vundef (count - first_count)) = count - first_count)
    by (rewrite Zlength_Zrepeat; lia).
  rewrite (cells_app memory_share _ _ first_count count pointer written_length empty_length).
  rewrite (bytes_of_length memory_share bytes first_count) by exact bytes_length. reflexivity.
Qed.

Lemma no_cell : forall memory_share pointer, data_at_ memory_share (tarray tuchar 0) pointer |-- emp.
Proof.
  intros. change (data_at_ memory_share (tarray tuchar 0) pointer) with (bytes_at memory_share [] pointer).
  rewrite bytes_at_nil. entailer!.
Qed.

(* One more piece written after the bytes already there. *)
Lemma bytes_joined : forall memory_share first second place pointer, Zlength first = place ->
  bytes_at memory_share first pointer * bytes_at memory_share second (offset_val place pointer)
  |-- bytes_at memory_share (first ++ second) pointer.
Proof. intros. subst place. rewrite bytes_at_app. apply derives_refl. Qed.

(* An array of any elements, cut where it is known to be an array. *)
Lemma array_cut_in_two : forall memory_share element (first second : list (reptype element)) first_count count pointer,
  field_compatible (tarray element count) [] pointer ->
  Zlength first = first_count -> Zlength second = count - first_count ->
  data_at memory_share (tarray element count) (first ++ second) pointer
  = (data_at memory_share (tarray element first_count) first pointer
     * data_at memory_share (tarray element (count - first_count)) second
         (offset_val (sizeof element * first_count) pointer))%logic.
Proof.
  intros memory_share element first second first_count count pointer fits first_length second_length.
  pose proof (Zlength_nonneg first). pose proof (Zlength_nonneg second).
  rewrite (split2_data_at_Tarray_app first_count) by assumption.
  rewrite field_address0_offset by auto with field_compatible.
  simpl nested_field_offset. rewrite Z.add_0_l. reflexivity.
Qed.

(* Before the first piece, and after the last. *)
Lemma nothing_written : forall memory_share count pointer, 0 <= count ->
  data_at_ memory_share (tarray tuchar count) pointer
  |-- bytes_at memory_share [] pointer * data_at_ memory_share (tarray tuchar (count - 0)) (offset_val 0 pointer).
Proof.
  intros memory_share count pointer nonnegative.
  rewrite (empty_cells_cut memory_share 0 count pointer) by lia. apply derives_refl.
Qed.

Lemma everything_written : forall memory_share count place pointer, count = place ->
  data_at_ memory_share (tarray tuchar (count - place)) (offset_val place pointer) |-- emp.
Proof. intros. subst place. rewrite Z.sub_diag. apply no_cell. Qed.

(* The next piece, taken from the cells not written. *)
Lemma next_cells : forall memory_share piece count place pointer, 0 <= piece <= count - place ->
  data_at_ memory_share (tarray tuchar (count - place)) (offset_val place pointer)
  = (data_at_ memory_share (tarray tuchar piece) (offset_val place pointer)
     * data_at_ memory_share (tarray tuchar (count - (place + piece))) (offset_val (place + piece) pointer))%logic.
Proof.
  intros memory_share piece count place pointer inside.
  rewrite (empty_cells_cut memory_share piece) by exact inside. rewrite offset_offset_val, Z.sub_add_distr. reflexivity.
Qed.
