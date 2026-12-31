(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The decoding of a signature with state in C (src/signature.h). *)

Require Import VST.floyd.proofauto.
From ShrincsC Require Import library.
From ShrincsProofsC Require Import SpecificationSha256 SpecificationStateful SpecificationVerify ProgramStandardLibrary
  ProgramTrees ProgramSignature ParameterSizes Words HashFacts BigEndian Cells VerifAddresses VerifStream.
Local Open Scope Z_scope.

(* ---- The number whose big-endian encoding is some bytes ---- *)

Lemma number_of_one_more : forall bytes last, number_of (bytes ++ [last]) = number_of bytes * 256 + Byte.unsigned last.
Proof.
  intros. unfold number_of, from_bytes. rewrite byte_values_app, fold_left_app. cbn [byte_values map fold_left].
  rewrite Z2Nat.id by rep_lia. lia.
Qed.

Lemma number_of_bound : forall bytes, 0 <= number_of bytes < 256 ^ Zlength bytes.
Proof.
  induction bytes as [| last others induction_hypothesis] using rev_ind.
  - split; reflexivity || discriminate.
  - pose proof (Zlength_nonneg others). rewrite number_of_one_more, Zlength_app.
    change (Zlength [last]) with 1. rewrite Z.pow_add_r by lia. change (256 ^ 1) with 256. rep_lia.
Qed.

(* What was written in the detail of a refusal, forgotten. *)
Ltac detail_forgotten detail_share detail :=
  match goal with |- context [data_at detail_share t_error_detail ?written detail] =>
    let contents := fresh "contents" in
    set (contents := written); sep_apply (data_at_data_at_ detail_share t_error_detail contents detail); clear contents end.

Lemma body_decode_leaf_index : semax_body Vprog Gprog f_shrincs_decode_leaf_index decode_leaf_index_spec.
Proof.
  start_function. rename H into short, H0 into height_range.
  pose proof (Zlength_nonneg index_bytes) as some_bytes. pose proof (number_of_bound index_bytes) as index_range.
  assert (all_small : 256 ^ Zlength index_bytes <= 256 ^ 4) by (apply Z.pow_le_mono_r; lia). change (256 ^ 4) with 4294967296 in all_small.
  forward.
  forward_for_simple_bound (Zlength index_bytes) (EX done : Z,
    PROP ()
    LOCAL (temp _value (Vint (Int.repr (number_of (sublist 0 done index_bytes)))); temp _leaf_index leaf_index;
           temp _index_bytes bytes_pointer; temp _index_size_bytes (Vlong (Int64.repr (Zlength index_bytes)));
           temp _leaf_depth (Vint (Int.repr (255 - height))); temp _detail detail)
    SEP (data_at_ index_share tuint leaf_index; bytes_at bytes_share index_bytes bytes_pointer;
         data_at_ detail_share t_error_detail detail))%assert.
  - entailer!.
  - rename i into done, H into inside.
    pose proof (number_of_bound (sublist 0 done index_bytes)) as held_range. rewrite Zlength_sublist, Z.sub_0_r in held_range by lia.
    assert (held_small : 256 ^ done <= 256 ^ 3) by (apply Z.pow_le_mono_r; lia). change (256 ^ 3) with 16777216 in held_small.
    unfold bytes_at. forward.
    { entailer!. simpl. rewrite Int.unsigned_repr by rep_lia. rep_lia. }
    rewrite Znth_map by lia. forward. fold (bytes_at bytes_share index_bytes bytes_pointer). entailer!.
    unfold Vubyte. simpl. rewrite append_byte_word by (change (2 ^ 24) with 16777216; rep_lia).
    rewrite (sublist_split 0 done (done + 1)), (sublist_len_1 done), number_of_one_more by lia. reflexivity.
  - rewrite sublist_same by lia. set (index := number_of index_bytes) in *.
    forward_if (PROP ()
      LOCAL (temp _t'1 (Vint (if index_fits height index then Int.one else Int.zero)); temp _value (Vint (Int.repr index));
             temp _leaf_index leaf_index; temp _leaf_depth (Vint (Int.repr (255 - height))); temp _detail detail)
      SEP (data_at_ index_share tuint leaf_index; bytes_at bytes_share index_bytes bytes_pointer;
           data_at_ detail_share t_error_detail detail))%assert.
    + forward. entailer!. unfold index_fits. destruct (Z.leb_spec 32 (255 - height)); [reflexivity | lia].
    + forward. entailer!. unfold index_fits. destruct (Z.leb_spec 32 (255 - height)); [lia |]. cbn [orb].
      assert (depth_small : 0 < 2 ^ (255 - height) <= 2 ^ 31)
        by (split; [apply Z.pow_pos_nonneg; lia | apply Z.pow_le_mono_r; lia]).
      change (2 ^ 31) with 2147483648 in depth_small.
      rewrite Int.shl_mul_two_p, two_p_correct, mul_repr, (Int.unsigned_repr (255 - height)), Z.mul_1_l by rep_lia.
      unfold Int.ltu. rewrite !Int.unsigned_repr by rep_lia.
      destruct (Z.ltb_spec index (2 ^ (255 - height))), (zlt index (2 ^ (255 - height))); reflexivity || lia.
    + forward. destruct (index_fits height index) eqn: fits.
      * forward_if; [exfalso; discriminate |]. forward. forward. Exists Int.zero. entailer!. split; reflexivity.
      * forward_if; [| exfalso; apply H; reflexivity]. forward. forward. forward.
        detail_forgotten detail_share detail.
        Exists (Int.repr 13). entailer!. split; discriminate.
Qed.

(* ---- The places ---- *)

Lemma index_size_range : forall height, 0 <= height < 255 -> 1 <= leaf_index_size (255 - height) <= 4.
Proof.
  intros height height_range. unfold leaf_index_size.
  split; [apply Z.div_le_lower_bound; lia | apply Z.lt_succ_r, Z.div_lt_upper_bound; lia].
Qed.

Definition length_allowed (signature : list byte) : bool :=
  ((548 <=? Zlength signature) && (Zlength signature <=? 4615))%bool.

Lemma body_decode_stateful : semax_body Vprog Gprog f_shrincs_decode_stateful decode_stateful_spec.
Proof.
  start_function. rename H into height_range, H0 into some_bytes.
  parameter_cut_to_its_size.
  pose proof (index_size_range height height_range) as size_range.
  (* The least and the greatest length: 548 and 4615. *)
  forward_if (temp _t'1 (Vint (Int.repr 1))).
  { forward. entailer!. }
  { exfalso. rep_lia. }
  forward_if (temp _t'2 (Vint (if length_allowed signature then Int.zero else Int.one))).
  { forward. entailer!. match type of H with _ < ?least => change least with 548 in H end.
    unfold length_allowed. destruct (Z.leb_spec 548 (Zlength signature)); [lia | reflexivity]. }
  { match type of H with _ >= ?least => change least with 548 in H end.
    forward_if (temp _t'3 (Vint (Int.repr 32))).
    { exfalso. rep_lia. }
    { forward. entailer!. }
    forward. entailer!. match goal with |- context [Int.unsigned ?greatest] => change (Int.unsigned greatest) with 4615 end.
    simpl. unfold Int64.ltu, length_allowed. rewrite !Int64.unsigned_repr by rep_lia.
    destruct (Z.leb_spec 548 (Zlength signature)); [| lia].
    destruct (Z.leb_spec (Zlength signature) 4615), (zlt 4615 (Zlength signature)); reflexivity || lia. }
  assert (refused_or_not : well_formed signature height
      = (length_allowed signature && (index_fits height (leaf_index_of signature height)
           && (Zlength signature =? header_size height + 514 + 16 * (255 - height))))%bool)
    by (unfold well_formed, length_allowed; rewrite !andb_assoc; reflexivity).
  destruct (length_allowed signature) eqn: allowed; cbn [andb] in refused_or_not.
  { forward_if; [exfalso; apply H; reflexivity |]. clear H.
    unfold length_allowed in allowed. apply andb_true_iff in allowed. rewrite !Z.leb_le in allowed.
    assert_PROP (isptr signature_pointer) as somewhere by (unfold bytes_at; entailer!).
    forward. rewrite sub_repr.
    forward_if (temp _t'4 (Vint (Int.repr (Z.min (255 - height) 32)))).
    { forward. entailer!. do 2 f_equal. lia. }
    { forward. entailer!. do 2 f_equal. lia. }
    forward. forward. forward. forward.
    assert (size_there : Int.unsigned (Int.divu (Int.sub (Int.add (Int.repr (Z.min (255 - height) 32)) (Int.repr 8)) (Int.repr 1))
          (Int.repr 8)) = leaf_index_size (255 - height)).
    { rewrite add_repr, sub_repr. unfold Int.divu, leaf_index_size.
      rewrite (Int.unsigned_repr 8), (Int.unsigned_repr (_ + 8 - 1)) by rep_lia.
      replace (Z.min (255 - height) 32 + 8 - 1) with (Z.min (255 - height) 32 + 7) by lia.
      unfold leaf_index_size in size_range. rewrite Int.unsigned_repr by rep_lia. reflexivity. }
    rewrite size_there. clear size_there. set (index_size := leaf_index_size (255 - height)) in *.
    assert (first_place : force_val (sem_binary_operation' Oadd (tptr tuchar) tuint signature_pointer (Vint (Int.repr 1)))
        = offset_val 1 signature_pointer) by (destruct signature_pointer; try contradiction; reflexivity).
    rewrite first_place. clear first_place.
    assert (index_place : force_val (sem_binary_operation' Oadd (tptr tuchar) tuint (offset_val 1 signature_pointer)
          (Vint (Int.repr 16))) = offset_val 17 signature_pointer).
    { destruct signature_pointer; try contradiction. simpl. f_equal. rewrite Ptrofs.add_assoc. f_equal. }
    rewrite index_place. clear index_place.
    assert (header_is : header_size height = 17 + index_size) by reflexivity.
    set (index_bytes := sublist 17 (header_size height) signature).
    assert (index_bytes_length : Zlength index_bytes = index_size) by (unfold index_bytes; rewrite Zlength_sublist by lia; lia).
    rewrite (bytes_cut_in_three signature_share signature 17 (header_size height)) by lia. Intros.
    fold index_bytes.
    sep_apply (data_at_data_at_ Tsh tuint (Vint (Int.repr 0)) v_leaf_index).
    rewrite <- index_bytes_length at 1.
    (* The call apart from the assignment that follows it. *)
    rewrite <- seq_assoc.
    forward_call (v_leaf_index, offset_val 17 signature_pointer, detail, Tsh, signature_share, detail_share, index_bytes, height).
    Intros status. rename H into status_is.
    forward.
    assert (index_is : leaf_index_of signature height = number_of index_bytes) by reflexivity.
    rewrite index_is in refused_or_not. set (index := number_of index_bytes) in *.
    assert (joined : bytes_at signature_share (sublist 0 17 signature) signature_pointer
        * bytes_at signature_share index_bytes (offset_val 17 signature_pointer)
        * bytes_at signature_share (sublist (header_size height) (Zlength signature) signature)
            (offset_val (header_size height) signature_pointer)
        |-- bytes_at signature_share signature signature_pointer)
      by (rewrite (bytes_cut_in_three signature_share signature 17 (header_size height)) by lia; apply derives_refl).
    sep_apply joined. clear joined. rewrite index_bytes_length.
    destruct (index_fits height index) eqn: fits; cbn [andb] in refused_or_not.
    { assert (no_refusal : status = Int.zero) by (apply status_is; reflexivity). subst status. clear status_is.
      forward_if; [discriminate |]. clear H.
      forward. forward. forward.
      change (Int.unsigned (Int.add (Int.repr 2) (Int.mul (Int.repr 32) (Int.repr 16)))) with 514.
      change (Int.unsigned (Int.add (Int.repr 1) (Int.repr 16))) with 17. change (Int.unsigned (Int.repr 16)) with 16.
      rewrite (Int.unsigned_repr (255 - height)) by rep_lia. rewrite mul64_repr, !add64_repr, sub64_repr.
      destruct (Z.eqb_spec (Zlength signature) (header_size height + 514 + 16 * (255 - height))) as [right_length | wrong_length].
      { forward_if.
        { exfalso. rewrite right_length, header_is in H. apply H. f_equal. lia. }
        clear H.
        (* The counter and the values that follow the index. *)
        set (counter_bytes := sublist (17 + index_size) (17 + index_size + 2) signature).
        assert (counter_length : Zlength counter_bytes = 2) by (unfold counter_bytes; rewrite Zlength_sublist by lia; lia).
        rewrite (bytes_cut_in_three signature_share signature (17 + index_size) (17 + index_size + 2)) by lia. Intros.
        fold counter_bytes. rewrite (bytes_of_length signature_share counter_bytes 2) by exact counter_length.
        forward.
        assert (part_place : force_val (sem_binary_operation' Oadd (tptr tuchar) tulong (offset_val 17 signature_pointer)
              (Vlong (Int64.repr index_size))) = offset_val (17 + index_size) signature_pointer).
        { destruct signature_pointer; try contradiction. simpl. rewrite ptrofs_of_int64_int64_repr by reflexivity.
          rewrite ptrofs_mul_repr, Z.mul_1_l, Ptrofs.add_assoc, ptrofs_add_repr. reflexivity. }
        rewrite part_place. clear part_place.
        forward. forward. forward. forward. forward.
        { entailer!. simpl. rewrite Int.unsigned_repr by rep_lia. rep_lia. }
        rewrite Znth_map by lia. forward.
        { entailer!. simpl. rewrite Int.unsigned_repr by rep_lia. rep_lia. }
        rewrite Znth_map by lia. forward. forward. forward. forward. forward. forward.
        assert (counter_is : Int.zero_ext 16 (Int.zero_ext 16 (Int.or
              (Int.shl (Int.repr (Byte.unsigned (Znth 0 counter_bytes))) (Int.repr 8))
              (Int.repr (Byte.unsigned (Znth 1 counter_bytes))))) = Int.repr (counter_of signature height)).
        { rewrite Int.zero_ext_idem, append_byte_word by (try (change (2 ^ 24) with 16777216); rep_lia).
          rewrite zero_ext_inrange by (simpl; rewrite Int.unsigned_repr by rep_lia; rep_lia).
          f_equal. change (counter_of signature height) with (number_of counter_bytes).
          replace counter_bytes with ([Znth 0 counter_bytes] ++ [Znth 1 counter_bytes]) at 3 by list_solve.
          rewrite number_of_one_more. pose proof (number_of_one_more [] (Znth 0 counter_bytes)) as first_byte.
          cbn [app] in first_byte. rewrite first_byte. change (number_of []) with 0. lia. }
        rewrite counter_is, refused_or_not. Exists Int.zero.
        set (index_size := leaf_index_size (255 - height)) in *. change (number_of index_bytes) with (leaf_index_of signature height).
        rewrite (bytes_cut_in_three signature_share signature (17 + index_size) (17 + index_size + 2)) by lia. fold counter_bytes.
        rewrite <- (bytes_of_length signature_share counter_bytes 2) by exact counter_length.
        unfold view_of. rewrite header_is.
        replace (17 + index_size + 514) with (17 + index_size + 2 + 32 * 16) by lia. entailer!. split; reflexivity. }
      (* The length is not the one that the first byte gives. *)
      forward_if.
      { forward. forward. forward.
        rewrite refused_or_not. detail_forgotten detail_share detail. Exists (Int.repr 14). entailer!. split; discriminate. }
      { exfalso. apply Int64.same_if_eq in H. apply repr_inj_unsigned64 in H; [| rep_lia | rep_lia]. apply wrong_length. rewrite header_is. lia. } }
    (* No leaf of this index at this depth. *)
    { assert (a_refusal : status <> Int.zero) by (intros none; apply status_is in none; discriminate).
      forward_if.
      { forward. rewrite refused_or_not. Exists status. entailer!. }
      { exfalso. apply a_refusal, H. } } }
  (* A length that no signature with state has. *)
  forward_if; [| discriminate].
  forward. forward. rewrite refused_or_not. detail_forgotten detail_share detail. Exists (Int.repr 12). entailer!.
  split; discriminate.
Qed.
