(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* base_2b of the C library (shrincs_base_2b, src/indexes.h), as clightgen (CompCert, INRIA) read
   it, computes the specification base2b: proved with VST (Verifiable C). *)

Require Import VST.floyd.proofauto.
From ShrincsC Require Import library.
From ShrincsProofsC Require Import SpecificationBase2b ProgramIndexes Words.
Local Open Scope Z_scope.


(* ---- The specification, in the integers of VST ---- *)

Lemma bits_value_bound : forall values start width,
  0 <= Z.of_nat (bits_value values start width) < 2 ^ Z.of_nat width.
Proof.
  intros. pose proof (bits_value_lt values start width).
  replace (2 ^ Z.of_nat width) with (Z.of_nat (2 ^ width)) by (rewrite Nat2Z.inj_pow; reflexivity).
  lia.
Qed.

Lemma bits_value_split : forall values start first second,
  Z.of_nat (bits_value values start (first + second))
  = Z.of_nat (bits_value values start first) * 2 ^ Z.of_nat second
    + Z.of_nat (bits_value values (start + first) second).
Proof.
  intros. rewrite bits_value_add, Nat2Z.inj_add, Nat2Z.inj_mul, Nat2Z.inj_pow. reflexivity.
Qed.

Lemma byte_values_bound : forall bytes, Forall (fun value => value < 256)%nat (byte_values bytes).
Proof.
  intros. unfold byte_values. rewrite Forall_map. apply Forall_forall.
  intros element _. pose proof (Byte.unsigned_range element) as in_range.
  change Byte.modulus with 256 in in_range.
  apply Nat2Z.inj_lt. rewrite Z2Nat.id by lia. simpl. lia.
Qed.

(* The byte the code reads, or zero past the end. *)
Lemma byte_at_inside : forall bytes index, 0 <= index < Zlength bytes ->
  Z.of_nat (byte_at (byte_values bytes) (Z.to_nat index)) = Byte.unsigned (Znth index bytes).
Proof.
  intros bytes index inside. rewrite byte_at_nth_error. unfold byte_values.
  rewrite nth_error_map, (nth_error_nth' bytes Byte.zero) by (rewrite <- ZtoNat_Zlength; lia).
  simpl. pose proof (Byte.unsigned_range (nth (Z.to_nat index) bytes Byte.zero)).
  rewrite Z2Nat.id by lia. unfold Znth.
  destruct (Z_lt_dec index 0) as [negative | _]; [lia | reflexivity].
Qed.

Lemma byte_at_outside : forall bytes index, Zlength bytes <= index ->
  byte_at (byte_values bytes) (Z.to_nat index) = 0%nat.
Proof.
  intros bytes index outside. rewrite byte_at_nth_error. unfold byte_values.
  rewrite nth_error_map, (proj2 (nth_error_None bytes (Z.to_nat index)))
    by (rewrite <- ZtoNat_Zlength; lia).
  reflexivity.
Qed.

Lemma byte_at_bound : forall bytes index, (byte_at (byte_values bytes) index < 256)%nat.
Proof.
  intros bytes index. rewrite byte_at_nth_error. destruct (nth_error _ _) as [byte |] eqn:lookup; [| lia].
  apply nth_error_In in lookup. pose proof (byte_values_bound bytes) as all_bytes.
  rewrite Forall_forall in all_bytes. exact (all_bytes byte lookup).
Qed.

(* One more byte in the accumulator: its bits follow the ones held. *)
Lemma accumulator_step : forall values start held_bits next,
  Forall (fun value => value < 256)%nat values -> (start + held_bits = 8 * next)%nat ->
  Z.of_nat (bits_value values start (held_bits + 8))
  = Z.of_nat (bits_value values start held_bits) * 256 + Z.of_nat (byte_at values next).
Proof.
  intros values start held_bits next all_bytes ends_at_byte.
  rewrite bits_value_split, ends_at_byte, bits_value_byte by exact all_bytes. reflexivity.
Qed.

(* The value written at `index`: the zero there becomes it. *)
Lemma stored_step : forall values bits index count, 0 <= index < count ->
  upd_Znth index
    (stored (base2b values bits (Z.to_nat index)) ++ Zrepeat Vundef (count - index))
    (Vint (Int.repr (Z.of_nat (bits_value values (Z.to_nat index * bits) bits))))
  = stored (base2b values bits (Z.to_nat (index + 1))) ++ Zrepeat Vundef (count - (index + 1)).
Proof.
  intros values bits index count index_range.
  rewrite Z2Nat.inj_add by lia. change (Z.to_nat 1) with 1%nat. rewrite Nat.add_1_r.
  rewrite base2b_succ. unfold stored. rewrite map_app.
  assert (prefix_length : Zlength (map (fun value => Vint (Int.repr (Z.of_nat value)))
    (base2b values bits (Z.to_nat index))) = index).
  { rewrite Zlength_map, Zlength_correct, base2b_length. lia. }
  list_solve.
Qed.

Lemma body_base_2b : semax_body Vprog Gprog f_shrincs_base_2b base_2b_spec.
Proof.
  start_function.
  rename H into bits_range, H0 into count_nonnegative, H1 into count_room, H2 into length_fits.
  set (values := byte_values bytes).
  forward.
  forward.
  forward.
  forward.
  { entailer!. change (Int.unsigned Int.iwordsize) with 32. lia. }
  rewrite low_mask_word by lia.
  forward_for_simple_bound count
    (EX index : Z, EX next : Z, EX held : Z, EX held_bits : Z,
     PROP ((0 <= held_bits <= 7)%Z; (0 <= next <= 2 * index)%Z;
           (index * bits + held_bits = 8 * next)%Z;
           held = Z.of_nat (bits_value values (Z.to_nat (index * bits)%Z) (Z.to_nat held_bits)))
     LOCAL (temp _next_byte (Vlong (Int64.repr next)); temp _accumulator (Vint (Int.repr held));
            temp _accumulated_bits (Vint (Int.repr held_bits));
            temp _value_mask (Vint (Int.repr (2 ^ bits - 1))); temp _values values_pointer;
            temp _out_count (Vlong (Int64.repr count)); temp _bytes bytes_pointer;
            temp _byte_count (Vlong (Int64.repr (Zlength bytes)));
            temp _bits_per_value (Vint (Int.repr bits)))
     SEP (data_at values_share (tarray tushort count)
            (stored (base2b values (Z.to_nat bits) (Z.to_nat index)) ++ Zrepeat Vundef (count - index)%Z)
            values_pointer;
          data_at bytes_share (tarray tuchar (Zlength bytes)) (map Vubyte bytes) bytes_pointer))%assert.
  - Exists 0 0 0. entailer!.
    replace (stored (base2b values (Z.to_nat bits) (Z.to_nat 0))) with (@nil val) by reflexivity.
    rewrite app_nil_l. unfold data_at_. apply derives_refl.
  - Intros.
    rename H into index_range, H0 into held_bits_range, H1 into next_range,
      H2 into ends_at_byte, H3 into held_is.
    assert (start_nonnegative : 0 <= i * bits) by nia.
    forward_while
      (EX next1 : Z, EX held1 : Z, EX held_bits1 : Z,
       PROP ((next <= next1)%Z; (held_bits1 = held_bits + 8 * (next1 - next))%Z;
             (held_bits1 <= bits + 7)%Z; (i * bits + held_bits1 = 8 * next1)%Z;
             held1 = Z.of_nat (bits_value values (Z.to_nat (i * bits)%Z) (Z.to_nat held_bits1)))
       LOCAL (temp _i (Vlong (Int64.repr i)); temp _next_byte (Vlong (Int64.repr next1));
              temp _accumulator (Vint (Int.repr held1));
              temp _accumulated_bits (Vint (Int.repr held_bits1));
              temp _value_mask (Vint (Int.repr (2 ^ bits - 1))); temp _values values_pointer;
              temp _out_count (Vlong (Int64.repr count)); temp _bytes bytes_pointer;
              temp _byte_count (Vlong (Int64.repr (Zlength bytes)));
              temp _bits_per_value (Vint (Int.repr bits)))
       SEP (data_at values_share (tarray tushort count)
              (stored (base2b values (Z.to_nat bits) (Z.to_nat i))
                 ++ Zrepeat Vundef (count - i)%Z) values_pointer;
            data_at bytes_share (tarray tuchar (Zlength bytes)) (map Vubyte bytes) bytes_pointer))%assert.
    + Exists next held held_bits.
      entailer!.
    + entailer!.
    + rename HRE into still_short, H into next_grows, H0 into held_bits_count,
        H1 into held_bits_high, H2 into ends_at_byte1, H3 into held1_is.
      forward_if
        (PROP ()
         LOCAL (temp _t'1 (Vint (Int.repr (Z.of_nat (byte_at values (Z.to_nat next1)))));
                temp _i (Vlong (Int64.repr i)); temp _next_byte (Vlong (Int64.repr next1));
                temp _accumulator (Vint (Int.repr held1));
                temp _accumulated_bits (Vint (Int.repr held_bits1));
                temp _value_mask (Vint (Int.repr (2 ^ bits - 1))); temp _values values_pointer;
                temp _out_count (Vlong (Int64.repr count)); temp _bytes bytes_pointer;
                temp _byte_count (Vlong (Int64.repr (Zlength bytes)));
                temp _bits_per_value (Vint (Int.repr bits)))
         SEP (data_at values_share (tarray tushort count)
                (stored (base2b values (Z.to_nat bits) (Z.to_nat i))
                   ++ Zrepeat Vundef (count - i)%Z) values_pointer;
              data_at bytes_share (tarray tuchar (Zlength bytes)) (map Vubyte bytes) bytes_pointer)).
      * assert (next1_room : 0 <= next1 <= 2 * count) by lia.
        rename H into inside.
        forward.
        { entailer!. pose proof (Byte.unsigned_range (Znth next1 bytes)).
          simpl. rewrite Int.unsigned_repr by rep_lia. rep_lia. }
        forward.
        entailer!.
        unfold values. rewrite byte_at_inside by lia. reflexivity.
      * assert (next1_room : 0 <= next1 <= 2 * count) by lia.
        assert (outside : Zlength bytes <= next1) by lia.
        forward.
        entailer!.
        unfold values. rewrite byte_at_outside by lia. reflexivity.
      * pose proof (byte_at_bound bytes (Z.to_nat next1)) as byte_fits. fold values in byte_fits.
        assert (held1_fits : 0 <= held1 < 2 ^ 24).
        { rewrite held1_is. pose proof (bits_value_bound values (Z.to_nat (i * bits)) (Z.to_nat held_bits1)).
          assert (2 ^ Z.of_nat (Z.to_nat held_bits1) <= 2 ^ 24) by (apply Z.pow_le_mono_r; lia). lia. }
        forward.
        forward.
        forward.
        forward.
        Exists ((next1 + 1, held1 * 256 + Z.of_nat (byte_at values (Z.to_nat next1))), held_bits1 + 8).
        entailer!.
        { repeat split; try lia.
          replace (Z.to_nat (held_bits + 8 * (next1 - next) + 8))
            with (Z.to_nat (held_bits + 8 * (next1 - next)) + 8)%nat by lia.
          symmetry. apply accumulator_step; [apply byte_values_bound |].
          apply Nat2Z.inj. rewrite Nat2Z.inj_add, Nat2Z.inj_mul, !Z2Nat.id by nia.
          change (Z.of_nat 8) with 8. lia.
          rewrite append_byte_word by lia. reflexivity. }
    + rename HRE into long_enough, H into next_grows, H0 into held_bits_count,
        H1 into held_bits_high, H2 into ends_at_byte1, H3 into held1_is.
      set (leftover := held_bits1 - bits).
      assert (leftover_range : 0 <= leftover <= 7) by (unfold leftover; lia).
      set (value := Z.of_nat (bits_value values (Z.to_nat (i * bits)) (Z.to_nat bits))).
      set (rest := Z.of_nat (bits_value values (Z.to_nat (i * bits) + Z.to_nat bits) (Z.to_nat leftover))).
      pose proof (bits_value_bound values (Z.to_nat (i * bits)) (Z.to_nat bits)) as value_bound.
      rewrite Z2Nat.id in value_bound by lia. fold value in value_bound.
      pose proof (bits_value_bound values (Z.to_nat (i * bits) + Z.to_nat bits) (Z.to_nat leftover))
        as rest_bound.
      rewrite Z2Nat.id in rest_bound by lia. fold rest in rest_bound.
      assert (held1_split : held1 = value * 2 ^ leftover + rest).
      { rewrite held1_is. replace (Z.to_nat held_bits1) with (Z.to_nat bits + Z.to_nat leftover)%nat
          by (unfold leftover; lia).
        rewrite bits_value_split, Z2Nat.id by lia. reflexivity. }
      assert (leftover_power : 1 <= 2 ^ leftover <= 2 ^ 7).
      { split; [pose proof (two_power_positive leftover ltac:(lia)); lia |].
        apply Z.pow_le_mono_r; lia. }
      assert (value_power : 2 ^ bits <= 2 ^ 16) by (apply Z.pow_le_mono_r; lia).
      assert (held1_fits : 0 <= held1 <= Int.max_unsigned) by (rewrite held1_split; assert (value * 2 ^ leftover < 2 ^ 16 * 2 ^ 7) by nia; rep_lia).
      forward.
      replace (Int.sub (Int.repr held_bits1) (Int.repr bits)) with (Int.repr leftover)
        by (rewrite sub_repr; reflexivity).
      forward.
      { entailer!. change (Int.unsigned Int.iwordsize) with 32. lia. }
      forward.
      { entailer!. change (Int.unsigned Int.iwordsize) with 32. lia. }
      Exists next1 rest leftover.
      entailer!.
      { split.
        - unfold rest. f_equal. f_equal.
          rewrite <- Z2Nat.inj_add by nia. f_equal. lia.
        - rewrite low_mask_word, and_mask_word by lia. rewrite held1_split.
          rewrite Z.add_comm, Z.mod_add, Z.mod_small by lia. reflexivity. }
      { rewrite shift_right_word, and_mask_word by lia. rewrite held1_split.
        rewrite Z.div_add_l, Z.div_small, Z.add_0_r, Z.mod_small by lia.
        rewrite !zero_extend_small by lia.
        replace value with (Z.of_nat (bits_value values (Z.to_nat i * Z.to_nat bits) (Z.to_nat bits)))
          by (unfold value; rewrite Z2Nat.inj_mul by lia; reflexivity).
        rewrite stored_step by lia. apply derives_refl. }
  - Intros next held held_bits.
    entailer!.
    rewrite Z.sub_diag. change (Zrepeat Vundef 0) with (@nil val). rewrite app_nil_r.
    apply derives_refl.
Qed.
