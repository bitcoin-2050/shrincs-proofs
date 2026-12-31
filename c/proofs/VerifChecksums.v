(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The WOTS-TW message map and the WOTS+C constant sum of the C library (src/indexes.h), as
   clightgen (CompCert, INRIA) read them, compute their specification: proved with VST. *)

Require Import VST.floyd.proofauto.
From ShrincsC Require Import library.
From ShrincsProofsC Require Import SpecificationBase2b SpecificationIndexes ProgramIndexes Words.
Local Open Scope Z_scope.

(* ---- Words and lists ---- *)

Lemma stored_length : forall values, Zlength (stored values) = Z.of_nat (length values).
Proof. intros. unfold stored. rewrite Zlength_map, Zlength_correct. reflexivity. Qed.

Lemma Znth_stored : forall values position, 0 <= position < Z.of_nat (length values) ->
  Znth position (stored values) = Vint (Int.repr (Z.of_nat (nth (Z.to_nat position) values 0%nat))).
Proof.
  intros values position inside. unfold stored.
  rewrite Znth_map by (rewrite Zlength_correct; lia).
  unfold Znth. destruct (Z_lt_dec position 0) as [negative | _]; [lia |].
  rewrite (nth_indep values _ 0%nat) by lia. reflexivity.
Qed.

(* A prefix one element longer. *)
Lemma firstn_succ_nth : forall (values : list nat) position, (position < length values)%nat ->
  firstn (S position) values = firstn position values ++ [nth position values 0%nat].
Proof.
  intros values. induction values as [| first rest induction_hypothesis]; intros position inside.
  - simpl in inside. lia.
  - destruct position as [| position]; [destruct rest; reflexivity |].
    simpl in inside. change (firstn (S (S position)) (first :: rest))
      with (first :: firstn (S position) rest).
    rewrite induction_hypothesis by lia. reflexivity.
Qed.

(* The values copied so far, then the cells not written yet. *)
Lemma stored_copy_step : forall values position total, 0 <= position < total ->
  position < Z.of_nat (length values) ->
  upd_Znth position (stored (firstn (Z.to_nat position) values) ++ Zrepeat Vundef (total - position))
    (Vint (Int.repr (Z.of_nat (nth (Z.to_nat position) values 0%nat))))
  = stored (firstn (Z.to_nat (position + 1)) values) ++ Zrepeat Vundef (total - (position + 1)).
Proof.
  intros values position total inside long_enough.
  rewrite Z2Nat.inj_add by lia. change (Z.to_nat 1) with 1%nat. rewrite Nat.add_1_r.
  rewrite (firstn_succ_nth values (Z.to_nat position)) by lia.
  unfold stored. rewrite map_app.
  assert (prefix_length : Zlength (map (fun value => Vint (Int.repr (Z.of_nat value)))
    (firstn (Z.to_nat position) values)) = position).
  { rewrite Zlength_map, Zlength_correct, length_firstn. lia. }
  list_solve.
Qed.

Lemma index_sum_firstn_step : forall values position, (position < length values)%nat ->
  index_sum (firstn (S position) values) = (index_sum (firstn position values) + nth position values 0)%nat.
Proof.
  intros values position inside. rewrite (firstn_succ_nth values position) by lia.
  apply index_sum_app.
Qed.

(* ---- The WOTS+C constant sum ---- *)

(* The values base_2b wrote, behind a name: VST's tactics would otherwise replace them by their
   32 terms. *)
Definition indexes_of (grind_hash : list byte) (values : list nat) : Prop :=
  values = base2b (byte_values grind_hash) chain_bits wots_c_chains.

Lemma body_wots_c_constant_sum_indexes :
  semax_body Vprog Gprog f_shrincs_wots_c_constant_sum_indexes wots_c_constant_sum_indexes_spec.
Proof.
  start_function.
  rename H into hash_length.
  forward_call (v_values, hash_pointer, Tsh, hash_share, 32, grind_hash, 4).
  { rewrite hash_length. entailer!. }
  { rewrite hash_length. cancel. }
  change (Z.to_nat 4) with chain_bits. change (Z.to_nat 32) with wots_c_chains.
  remember (base2b (byte_values grind_hash) chain_bits wots_c_chains) as values eqn:values_is.
  assert (values_length : length values = 32%nat) by (rewrite values_is; apply base2b_length).
  assert (values_small : forall value, In value values -> (value < 16)%nat)
    by (intros value member; rewrite values_is in member; apply (base2b_bound _ _ _ _ member)).
  assert (values_are : indexes_of grind_hash values) by exact values_is.
  clear values_is.
  forward.
  forward_for_simple_bound 32
    (EX position : Z,
     PROP ()
     LOCAL (temp _index_sum (Vint (Int.repr (Z.of_nat (index_sum (firstn (Z.to_nat position) values)))));
            lvar _values (tarray tushort 32) v_values; temp _indexes indexes_pointer;
            temp _grind_hash hash_pointer)
     SEP (data_at Tsh (tarray tushort 32) (stored values) v_values;
          data_at hash_share (tarray tuchar (Zlength grind_hash)) (map Vubyte grind_hash) hash_pointer;
          data_at indexes_share (tarray tuchar 32)
            (stored (firstn (Z.to_nat position) values) ++ Zrepeat Vundef (32 - position))
            indexes_pointer))%assert.
  - entailer!.
  - rename H into position_range.
    assert (value_small : (nth (Z.to_nat i) values 0 < 16)%nat)
      by (apply values_small, nth_In; lia).
    assert (sum_small : (index_sum (firstn (Z.to_nat i) values) <= 15 * Z.to_nat i)%nat)
      by (apply index_sum_firstn_bound; exact values_small).
    assert (value_fits : 0 <= Z.of_nat (nth (Z.to_nat i) values 0%nat) <= Int.max_unsigned) by rep_lia.
    forward.
    { entailer!. rewrite Znth_stored by lia. simpl. rewrite Int.unsigned_repr by rep_lia. rep_lia. }
    rewrite Znth_stored by lia.
    forward.
    forward.
    { entailer!. rewrite Znth_stored by lia. simpl. rewrite Int.unsigned_repr by rep_lia. rep_lia. }
    rewrite Znth_stored by lia.
    forward.
    entailer!.
    { f_equal. f_equal.
      rewrite Z2Nat.inj_add, Nat.add_1_r, index_sum_firstn_step by lia. lia. }
    rewrite !zero_extend_byte by lia.
    rewrite stored_copy_step by lia. apply derives_refl.
  - rewrite firstn_all2 by lia. rewrite Z.sub_diag. change (Zrepeat Vundef 0) with (@nil val).
    rewrite app_nil_r.
    assert (sum_small : (index_sum values <= 480)%nat).
    { pose proof (index_sum_firstn_bound values 32 values_small) as bounded.
      rewrite firstn_all2 in bounded by lia. lia. }
    forward.
    unfold indexes_of in values_are. subst values.
    rewrite hash_length.
    entailer!.
    match goal with |- context [Int.divu ?numerator ?denominator] =>
      replace (Int.divu numerator denominator) with (Int.repr 240) by reflexivity end.
    unfold constant_sum_found, wots_c_constant_sum_indexes. cbv zeta.
    destruct (Nat.eqb_spec (index_sum (base2b (byte_values grind_hash) chain_bits wots_c_chains))
      wots_c_constant_sum) as [same | different].
    + rewrite same. reflexivity.
    + rewrite Int.eq_false; [reflexivity |].
      intro equal. apply different. apply repr_inj_unsigned in equal; [| rep_lia | rep_lia].
      unfold wots_c_constant_sum. lia.
Qed.

(* ---- The WOTS-TW message map ---- *)

(* The indexes of the message base_2b wrote, behind a name for the same reason. *)
Definition message_indexes_of (message : list byte) (values : list nat) : Prop :=
  values = base2b (byte_values message) chain_bits wots_tw_message_chains.

(* Bits 4i to 4i + 3 of the checksum. *)
Definition checksum_index (checksum shift_index : Z) : Z := checksum / 2 ^ (4 * shift_index) mod 2 ^ 4.

(* The three checksum cells once `filled` of them are written, from the last one. *)
Definition checksum_cells (checksum filled : Z) : list val :=
  map (fun slot => if Z.ltb (2 - slot) filled then Vint (Int.repr (checksum_index checksum (2 - slot)))
                   else Vundef) [0; 1; 2].

Lemma checksum_cells_step : forall checksum filled, 0 <= filled < 3 ->
  upd_Znth (2 - filled) (checksum_cells checksum filled)
    (Vint (Int.repr (checksum_index checksum filled)))
  = checksum_cells checksum (filled + 1).
Proof.
  intros checksum filled range.
  assert (filled = 0 \/ filled = 1 \/ filled = 2) as [-> | [-> | ->]] by lia; reflexivity.
Qed.

(* A checksum index, read in natural numbers as the specification writes it. *)
Lemma checksum_index_of_nat : forall checksum shift_index,
  Z.of_nat (checksum / 2 ^ (chain_bits * shift_index) mod 2 ^ chain_bits)
  = checksum_index (Z.of_nat checksum) (Z.of_nat shift_index).
Proof.
  intros. unfold checksum_index, chain_bits.
  rewrite Nat2Z.inj_mod, Nat2Z.inj_div, !Nat2Z.inj_pow, Nat2Z.inj_mul. reflexivity.
Qed.

(* The three cells, once filled, are the checksum of the specification. *)
Lemma checksum_result : forall message values, message_indexes_of message values ->
  (index_sum values <= 480)%nat ->
  stored values ++ checksum_cells (480 - Z.of_nat (index_sum values)) 3
  = stored (wots_tw_message_to_indexes (byte_values message)).
Proof.
  intros message values values_are sum_small.
  unfold message_indexes_of in values_are.
  unfold wots_tw_message_to_indexes. rewrite <- values_are. cbv zeta.
  unfold stored. rewrite map_app. f_equal.
  change (rev (seq 0 wots_tw_checksum_chains)) with [2%nat; 1%nat; 0%nat].
  replace (480 - Z.of_nat (index_sum values)) with (Z.of_nat (wots_tw_checksum_max - index_sum values))
    by (unfold wots_tw_checksum_max; lia).
  unfold checksum_cells.
  cbn [map Z.ltb Z.compare Z.sub Z.add Z.opp Pos.compare Pos.compare_cont].
  rewrite !checksum_index_of_nat. reflexivity.
Qed.

Lemma body_wots_tw_message_to_indexes :
  semax_body Vprog Gprog f_shrincs_wots_tw_message_to_indexes wots_tw_message_to_indexes_spec.
Proof.
  start_function.
  rename H into message_length.
  forward_call (v_message_indexes, message_pointer, Tsh, message_share, 32, message, 4).
  { rewrite message_length. entailer!. }
  { rewrite message_length. cancel. }
  change (Z.to_nat 4) with chain_bits. change (Z.to_nat 32) with wots_tw_message_chains.
  remember (base2b (byte_values message) chain_bits wots_tw_message_chains) as values eqn:values_is.
  assert (values_length : length values = 32%nat) by (rewrite values_is; apply base2b_length).
  assert (values_small : forall value, In value values -> (value < 16)%nat)
    by (intros value member; rewrite values_is in member; apply (base2b_bound _ _ _ _ member)).
  assert (values_are : message_indexes_of message values) by exact values_is.
  clear values_is.
  forward.
  forward_for_simple_bound 32
    (EX position : Z,
     PROP ()
     LOCAL (temp _index_sum (Vint (Int.repr (Z.of_nat (index_sum (firstn (Z.to_nat position) values)))));
            lvar _message_indexes (tarray tushort 32) v_message_indexes;
            temp _indexes indexes_pointer; temp _message message_pointer)
     SEP (data_at Tsh (tarray tushort 32) (stored values) v_message_indexes;
          data_at message_share (tarray tuchar (Zlength message)) (map Vubyte message) message_pointer;
          data_at indexes_share (tarray tuchar 35)
            (stored (firstn (Z.to_nat position) values) ++ Zrepeat Vundef (35 - position))
            indexes_pointer))%assert.
  - entailer!.
  - rename H into position_range.
    assert (value_small : (nth (Z.to_nat i) values 0 < 16)%nat)
      by (apply values_small, nth_In; lia).
    assert (sum_small : (index_sum (firstn (Z.to_nat i) values) <= 15 * Z.to_nat i)%nat)
      by (apply index_sum_firstn_bound; exact values_small).
    assert (value_fits : 0 <= Z.of_nat (nth (Z.to_nat i) values 0%nat) <= Int.max_unsigned) by rep_lia.
    forward.
    { entailer!. rewrite Znth_stored by lia. simpl. rewrite Int.unsigned_repr by rep_lia. rep_lia. }
    rewrite Znth_stored by lia.
    forward.
    forward.
    { entailer!. rewrite Znth_stored by lia. simpl. rewrite Int.unsigned_repr by rep_lia. rep_lia. }
    rewrite Znth_stored by lia.
    forward.
    entailer!.
    { f_equal. f_equal.
      rewrite Z2Nat.inj_add, Nat.add_1_r, index_sum_firstn_step by lia. lia. }
    rewrite !zero_extend_byte by lia.
    rewrite stored_copy_step by lia. apply derives_refl.
  - rewrite firstn_all2 by lia. change (35 - 32) with 3.
    assert (sum_small : (index_sum values <= 480)%nat).
    { pose proof (index_sum_firstn_bound values 32 values_small) as bounded.
      rewrite firstn_all2 in bounded by lia. lia. }
    forward.
    forward.
    match goal with |- context [Int.sub (Int.mul ?count ?last) (Int.repr ?sum)] =>
      replace (Int.sub (Int.mul count last) (Int.repr sum)) with (Int.repr (480 - sum))
        by (rewrite <- sub_repr; reflexivity) end.
    match goal with |- context [Int.sub (Int.shl (Int.repr 1) (Int.repr 4)) (Int.repr 1)] =>
      replace (Int.sub (Int.shl (Int.repr 1) (Int.repr 4)) (Int.repr 1)) with (Int.repr 15)
        by reflexivity end.
    set (checksum := 480 - Z.of_nat (index_sum values)).
    forward_for_simple_bound 3
      (EX filled : Z,
       PROP ()
       LOCAL (temp _checksum (Vint (Int.repr checksum)); temp _checksum_mask (Vint (Int.repr 15));
              lvar _message_indexes (tarray tushort 32) v_message_indexes;
              temp _indexes indexes_pointer; temp _message message_pointer)
       SEP (data_at Tsh (tarray tushort 32) (stored values) v_message_indexes;
            data_at message_share (tarray tuchar (Zlength message)) (map Vubyte message) message_pointer;
            data_at indexes_share (tarray tuchar 35) (stored values ++ checksum_cells checksum filled)
              indexes_pointer))%assert.
    + entailer!.
    + rename H into filled_range.
      forward.
      replace (Int64.unsigned (Int64.mul (Int64.repr (Int.unsigned (Int.repr 4))) (Int64.repr i)))
        with (4 * i) by (rewrite Int.unsigned_repr, mul64_repr, Int64.unsigned_repr by rep_lia; lia).
      assert (checksum_range : 0 <= checksum <= 480) by (unfold checksum; lia).
      forward.
      { entailer!. change (Int.unsigned Int.iwordsize) with 32. lia. }
      { entailer!. replace ((128 + 4 - 1) / 4 + (9 + 4 - 1) / 4 - 1) with 34 by reflexivity.
        rewrite Int.unsigned_repr by rep_lia. lia. }
      replace ((128 + 4 - 1) / 4 + (9 + 4 - 1) / 4 - 1) with 34 by reflexivity.
      rewrite Int.unsigned_repr by rep_lia.
      entailer!.
      assert (index_fits : 0 <= checksum_index checksum i < 2 ^ 8).
      { unfold checksum_index. pose proof (Z.mod_pos_bound (checksum / 2 ^ (4 * i)) (2 ^ 4)). lia. }
      replace (Int.repr 15) with (Int.repr (2 ^ 4 - 1)) by reflexivity.
      rewrite shift_right_word, and_mask_word by rep_lia.
      fold (checksum_index checksum i).
      rewrite !zero_extend_byte by lia.
      rewrite upd_Znth_app2 by (rewrite stored_length, values_length; unfold checksum_cells; simpl; lia).
      rewrite stored_length, values_length. change (Z.of_nat 32) with 32.
      replace (34 - i - 32) with (2 - i) by lia.
      rewrite checksum_cells_step by lia. apply derives_refl.
    + unfold checksum. rewrite (checksum_result message values values_are sum_small).
      rewrite message_length.
      entailer!.
Qed.
