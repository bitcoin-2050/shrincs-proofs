(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The constants of the library: what its source writes in them is what the promises of the functions ask of the memory.
   Without this, a wrong constant in the source would be refused by no proof. *)

Require Import VST.floyd.proofauto.
From ShrincsC Require Import library.
From ShrincsProofsC Require Import SpecificationSha256 ProgramSha256 ProgramStream ProgramStatelessDigest
  ProgramConstants.
Local Open Scope Z_scope.

(* The words an array starts with. *)
Lemma words_at_the_start : forall gv constant_share words block offset, (4 | Ptrofs.unsigned offset) ->
  Ptrofs.unsigned offset + 4 * Zlength words < Ptrofs.modulus ->
  init_data_list2pred gv (map Init_int32 words) constant_share (Vptr block offset)
  |-- data_at constant_share (tarray tuint (Zlength words)) (map Vint words) (Vptr block offset).
Proof.
  intros gv constant_share. induction words as [| word others induction_hypothesis]; intros block offset aligned inside.
  - rewrite data_at_zero_array_eq by (reflexivity || exact I). apply derives_refl.
  - pose proof (Zlength_nonneg others) as some_others. rewrite Zlength_cons in *. pose proof (Ptrofs.unsigned_range offset).
    assert (fits : field_compatible (tarray tuint (Z.succ (Zlength others))) [] (Vptr block offset)).
    { split3; [exact I | reflexivity | split3]; [| | exact I].
      - unfold size_compatible. simpl sizeof. rewrite Z.max_r by lia. lia.
      - apply align_compatible_rec_Tarray. intros place place_inside.
        eapply align_compatible_rec_by_value; [reflexivity |]. simpl. apply Z.divide_add_r; [exact aligned |].
        exists place. lia. }
    change (map Vint (word :: others)) with ([Vint word] ++ map Vint others).
    rewrite (split2_data_at_Tarray_app 1) by (rewrite ?Zlength_map; reflexivity || lia).
    rewrite field_address0_offset by auto with field_compatible.
    replace (Z.succ (Zlength others) - 1) with (Zlength others) by lia.
    cbn [map init_data_list2pred init_data_size]. apply sepcon_derives.
    + erewrite data_at_singleton_array_eq by reflexivity. unfold init_data2pred.
      apply derives_refl'.
      apply (mapsto_data_at' constant_share tuint (Vint word) (Vint word) (Vptr block offset));
        [reflexivity | reflexivity | | apply JMeq_refl].
      split3; [exact I | reflexivity | split3]; [| | exact I].
      * unfold size_compatible. simpl sizeof. lia.
      * eapply align_compatible_rec_by_value; [reflexivity | exact aligned].
    + simpl nested_field_offset. change (offset_val (0 + 4 * 1) (Vptr block offset))
        with (Vptr block (Ptrofs.add offset (Ptrofs.repr 4))).
      assert (next : Ptrofs.unsigned (Ptrofs.add offset (Ptrofs.repr 4)) = Ptrofs.unsigned offset + 4).
      { unfold Ptrofs.add. rewrite (Ptrofs.unsigned_repr 4) by rep_lia. apply Ptrofs.unsigned_repr. rep_lia. }
      apply induction_hypothesis; rewrite next; [apply Z.divide_add_r; [exact aligned | exists 1; reflexivity] | lia].
Qed.

(* The words a source writes, compared by their numbers: it writes the great ones as negative numbers. *)
Definition written_number (datum : init_data) : option Z :=
  match datum with Init_int32 word => Some (Int.unsigned word) | _ => None end.

Lemma same_words : forall written words,
  map written_number written = map (fun word => Some (Int.unsigned word)) words -> written = map Init_int32 words.
Proof.
  induction written as [| datum others induction_hypothesis]; intros [| word words] same; try discriminate; [reflexivity |].
  cbn [map] in same. injection same as first_same others_same. rewrite (induction_hypothesis words others_same).
  destruct datum; try discriminate. cbn [written_number] in first_same. injection first_same as numbers_same.
  apply (f_equal Int.repr) in numbers_same. rewrite !Int.repr_unsigned in numbers_same. rewrite numbers_same. reflexivity.
Qed.

(* A state is its eight words, at the start of a place of its own. *)
Lemma state_from_its_words : forall state_share (words : list val) pointer, headptr pointer ->
  data_at state_share (tarray tuint 8) words pointer |-- data_at state_share t_state words pointer.
Proof.
  intros state_share words pointer alone.
  assert (fits : field_compatible t_state (DOT _words) pointer).
  { apply headptr_field_compatible; [exact alone | reflexivity | split; [exact I | left; reflexivity] | reflexivity |].
    eapply align_compatible_rec_Tstruct; [reflexivity | reflexivity |].
    intros field field_type_here field_place type_is place_is. cbn in type_is, place_is.
    destruct (ident_eq field _words); [| discriminate]. injection type_is as <-. injection place_is as <-.
    apply align_compatible_rec_Tarray. intros place _. eapply align_compatible_rec_by_value; [reflexivity |].
    simpl. exists place. lia. }
  unfold_data_at (data_at state_share t_state _ pointer). rewrite field_at_data_at, field_address_offset by exact fits.
  simpl nested_field_offset. rewrite isptr_offset_val_zero by (apply headptr_isptr; exact alone). apply derives_refl.
Qed.

(* A definition found by its name is in the list. *)
Lemma definition_found : forall (definitions : list (ident * globdef Clight.fundef type)) name definition,
  find (fun candidate => Pos.eqb (fst candidate) name) definitions = Some (name, definition) ->
  In (name, definition) definitions.
Proof. intros definitions name definition found. apply find_some in found. exact (proj1 found). Qed.

Theorem constants_are_variables_of_the_program : Forall (fun '(name, variable) =>
  In (name, Gvar variable) (prog_defs prog) /\ gvar_readonly variable = true /\ gvar_volatile variable = false)
  constant_variables.
Proof.
  unfold prog. rewrite prog_defs_Clight_mkprogram.
  repeat apply Forall_cons; try apply Forall_nil;
    (split; [apply definition_found; vm_compute; reflexivity | split; reflexivity]).
Qed.

(* What the variables hold when the program starts, `globvar2pred` for the logic of VST, is what the promises ask: the
   constants of FIPS 180-4 and the four zeros of H_msg_sl. A global variable is the start of a place of its own. *)
Theorem constants_hold_what_the_specification_says : forall gv,
  Forall (fun '(name, _) => headptr (gv name)) constant_variables ->
  fold_right_sepcon (map (globvar2pred gv) constant_variables)
  |-- constants_in_memory gv * initial_state_in_memory gv * stateless_zeros_in_memory gv.
Proof.
  intros gv places. unfold constant_variables in *. rewrite !Forall_cons_iff in places.
  destruct places as ((round_block & round_place) & (state_block & state_place) & (zeros_block & zeros_place) & _).
  cbn [map fold_right_sepcon]. unfold globvar2pred. cbn [fst snd].
  change (gvar_volatile _) with false. change (gvar_readonly _) with true. cbv iota. cbn [readonly2share].
  assert (rounds_written : gvar_init v_SHRINCS_ROUND_CONSTANTS = map Init_int32 round_constants)
    by (apply same_words; vm_compute; reflexivity).
  assert (state_written : gvar_init v_SHRINCS_INITIAL_STATE = map Init_int32 [word_a initial_hash; word_b initial_hash;
      word_c initial_hash; word_d initial_hash; word_e initial_hash; word_f initial_hash; word_g initial_hash;
      word_h initial_hash])
    by (apply same_words; vm_compute; reflexivity).
  rewrite rounds_written, state_written, round_place, state_place, zeros_place, sepcon_emp, <- sepcon_assoc.
  unfold constants_in_memory, initial_state_in_memory, stateless_zeros_in_memory, bytes_at.
  rewrite round_place, state_place, zeros_place.
  repeat apply sepcon_derives.
  - apply (words_at_the_start gv Ers round_constants); [apply Z.divide_0_r | reflexivity].
  - eapply derives_trans; [apply words_at_the_start; [apply Z.divide_0_r | reflexivity] |].
    apply state_from_its_words. exists state_block. reflexivity.
  - apply (init_data_tarray_tuchar Ers gv zeros_block (repeat Int.zero 4)); [reflexivity |].
    repeat constructor; discriminate.
Qed.
