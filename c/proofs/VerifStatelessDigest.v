(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The digest a signature without state signs, in C (src/message_digest.h): H_msg_sl, then its three parts, cut where
   the BIP cuts them. *)

Require Import VST.floyd.proofauto.
From ShrincsC Require Import library.
From ShrincsProofsC Require Import SpecificationSha256 SpecificationHashes SpecificationStateful ProgramSha256
  ProgramStandardLibrary ProgramStream ProgramTweakable ProgramMessageDigest ProgramSignature ProgramStatelessDigest
  HashFacts Cells VerifStream VerifDigest VerifTweakable VerifMessageDigest VerifSignature.
Local Open Scope Z_scope.

(* ---- H_msg_sl ---- *)

(* The seven parts of the inner hash. *)
Definition inner_parts_without_leaf (randomizer public_seed root : message_part) (bound_message : list message_part)
    : list message_part := [randomizer; public_seed; root] ++ bound_message.

(* The eighth place of the spans stays empty when there is no leaf: it is set aside. *)
Lemma last_span_aside : forall (spans : list (val * val)) pointer,
  field_compatible (tarray t_byte_span 8) [] pointer -> Zlength spans = 7 ->
  data_at Tsh (tarray t_byte_span 8) (spans ++ [(Vundef, Vundef)]) pointer
  = (data_at Tsh (tarray t_byte_span 7) spans pointer
     * data_at Tsh (tarray t_byte_span 1) [(Vundef, Vundef)] (offset_val 112 pointer))%logic.
Proof.
  intros spans pointer fits seven.
  exact (array_cut_in_two Tsh t_byte_span spans [(Vundef, Vundef)] 7 8 pointer fits seven eq_refl).
Qed.

Lemma body_stateless_message_digest : semax_body Vprog ProgramStatelessDigest.Gprog f_shrincs_stateless_message_digest
  stateless_message_digest_spec.
Proof.
  start_function. rename H into readable_parts, H0 into hash_values, H1 into message_short.
  change (data_at_ Tsh (tarray (Tstruct _shrincs_byte_span noattr) 8) v_parts)
    with (data_at_ Tsh (tarray t_byte_span 8) v_parts).
  rewrite <- seq_assoc.
  forward_call (v_parts, key, nullval, bound, Tsh, key_share, bound_share, randomizer, public_seed, root, 0, others,
    context_length).
  forward. unfold bound_message_at. Intros. rename H into fits, H0 into others_length.
  set (message_parts := bound_parts bound_share context_length others bound) in *.
  set (parts := inner_parts_without_leaf randomizer public_seed root message_parts).
  assert (parts_count : Zlength parts = 7).
  { pose proof (bound_spans_length bound_share context_length others bound others_length) as four.
    rewrite Zlength_map in four. unfold parts, inner_parts_without_leaf. rewrite Zlength_app.
    change (3 + Zlength message_parts = 7). unfold message_parts. lia. }
  assert (spans_are : map span_of [randomizer; public_seed; root]
      ++ (if 0 =? 0 then [] else [(nullval, Vlong (Int64.repr 0))]) ++ map span_of message_parts
      ++ (if 0 =? 0 then [(Vundef, Vundef)] else []) = map span_of parts ++ [(Vundef, Vundef)]).
  { unfold parts, inner_parts_without_leaf. rewrite map_app, <- app_assoc. reflexivity. }
  rewrite spans_are.
  assert (parts_joined : concat (map part_bytes parts)
      = part_bytes randomizer ++ part_bytes public_seed ++ part_bytes root ++ bound_bytes context_length others).
  { unfold parts, inner_parts_without_leaf. rewrite map_app, concat_app. cbn [map concat].
    rewrite app_nil_r, <- !app_assoc. reflexivity. }
  assert (parts_split : parts_at parts = (parts_at [randomizer; public_seed; root] * parts_at message_parts)%logic)
    by (unfold parts, inner_parts_without_leaf; apply parts_at_app).
  assert (every_part_readable : Forall (fun part => readable_share (part_share part)) parts).
  { rewrite !Forall_cons_iff in readable_parts. unfold parts, inner_parts_without_leaf, message_parts, bound_parts.
    repeat constructor; try tauto; try assumption. }
  change (if 0 =? 0 then 7 else 8) with 7.
  assert_PROP (field_compatible (tarray t_byte_span 8) [] v_parts) as spans_fit by entailer!.
  assert (spans_length : Zlength (map span_of parts) = 7) by (rewrite Zlength_map; exact parts_count).
  rewrite (last_span_aside (map span_of parts) v_parts spans_fit spans_length). Intros.
  forward_call (engine_pointer, v_parts, v_inner, engine_share, Tsh, Tsh, parts, gv).
  { rewrite parts_count. entailer!. }
  { rewrite parts_count, parts_split. cancel. }
  { rewrite parts_joined, !Zlength_app.
    inversion_clear hash_values as [| ? ? randomizer_length rest].
    inversion_clear rest as [| ? ? public_seed_length rest1]. inversion_clear rest1 as [| ? ? root_length rest2].
    unfold hash_value_part in *. lia. }
  rewrite parts_joined, parts_split, parts_count. Intros.
  set (inner := sha256_bytes _).
  assert (key_readable : Forall (fun part => readable_share (part_share part)) [randomizer; public_seed; root])
    by (rewrite !Forall_cons_iff in readable_parts; repeat constructor; tauto).
  unfold stateless_zeros_in_memory.
  forward_call (engine_pointer, key, v_inner, gv _mgf1_first_counter, digest, engine_share, key_share, Tsh, Ers,
    digest_share, randomizer, public_seed, root, inner, Zrepeat Byte.zero 4, gv).
  { change (Zlength (Zrepeat Byte.zero 4)) with 4. lia. }
  assert (digest_is : sha256_bytes (part_bytes randomizer ++ part_bytes public_seed ++ inner ++ Zrepeat Byte.zero 4)
      = stateless_digest_bytes (part_bytes randomizer) (part_bytes public_seed) (part_bytes root)
          (bound_bytes context_length others)).
  { unfold stateless_digest_bytes, stateless_message_digest, sha256_bytes at 1.
    rewrite !byte_values_app. unfold inner. rewrite byte_values_of_digest, !byte_values_app. reflexivity. }
  rewrite digest_is.
  sep_apply (bytes_to_overwrite Tsh inner 32 v_inner ltac:(apply sha256_length)).
  gather_SEP (data_at Tsh (tarray t_byte_span 7) _ _) (data_at Tsh (tarray t_byte_span 1) _ _).
  rewrite <- (last_span_aside (map span_of parts) v_parts spans_fit spans_length).
  sep_apply (data_at_data_at_ Tsh (tarray t_byte_span 8) (map span_of parts ++ [(Vundef, Vundef)]) v_parts).
  unfold bound_message_at. fold message_parts. unfold stateless_zeros_in_memory.
  entailer!.
Qed.

(* ---- A number of eight bytes at most ---- *)

Lemma append_byte_long : forall held byte, 0 <= held < 2 ^ 56 -> 0 <= byte < 256 ->
  Int64.or (Int64.shl (Int64.repr held) (Int64.repr 8)) (Int64.repr byte) = Int64.repr (held * 256 + byte).
Proof.
  intros held byte held_fits byte_fits.
  rewrite Int64.shl_mul_two_p, two_p_correct, (Int64.unsigned_repr 8) by rep_lia.
  rewrite mul64_repr, or64_repr. f_equal. change (2 ^ 8) with 256.
  assert (disjoint : Z.land (held * 256) byte = 0).
  { replace byte with (Z.land (Z.ones 8) byte) at 1
      by (rewrite Z.land_comm, Z.land_ones by lia; apply Z.mod_small; change (2 ^ 8) with 256; lia).
    rewrite Z.land_assoc, Z.land_ones by lia. change (2 ^ 8) with 256. rewrite Z_mod_mult. apply Z.land_0_l. }
  rewrite <- Z.lxor_lor by exact disjoint. rewrite <- Z.add_nocarry_lxor by exact disjoint. reflexivity.
Qed.

Lemma body_big_endian_value : semax_body Vprog ProgramStatelessDigest.Gprog f_shrincs_big_endian_value
  big_endian_value_spec.
Proof.
  start_function. rename H into short. pose proof (Zlength_nonneg bytes) as some_bytes.
  forward.
  forward_for_simple_bound (Zlength bytes) (EX done : Z,
    PROP ()
    LOCAL (temp _value (Vlong (Int64.repr (number_of (sublist 0 done bytes)))); temp _bytes bytes_pointer;
           temp _count (Vlong (Int64.repr (Zlength bytes))))
    SEP (bytes_at bytes_share bytes bytes_pointer))%assert.
  - entailer!.
  - rename i into done, H into inside.
    pose proof (number_of_bound (sublist 0 done bytes)) as held_range.
    rewrite Zlength_sublist, Z.sub_0_r in held_range by lia.
    assert (held_small : 256 ^ done <= 256 ^ 7) by (apply Z.pow_le_mono_r; lia).
    change (256 ^ 7) with (2 ^ 56) in held_small.
    unfold bytes_at. forward.
    { entailer!. simpl. rewrite Int.unsigned_repr by rep_lia. rep_lia. }
    rewrite Znth_map by lia. forward. fold (bytes_at bytes_share bytes bytes_pointer). entailer!.
    rewrite append_byte_long by rep_lia.
    rewrite (sublist_split 0 done (done + 1)), (sublist_len_1 done), number_of_one_more by lia. reflexivity.
  - rewrite sublist_same by lia. forward.
Qed.

(* ---- The three parts ---- *)

Lemma digest_fields_cut : forall fields_share (fors_values : list val) (tree_index leaf_index : val) fields,
  data_at fields_share t_digest_fields (fors_values, (tree_index, leaf_index)) fields
  = (data_at fields_share (tarray tuchar 17) fors_values (fors_digest_in fields)
     * field_at fields_share t_digest_fields (DOT _tree_index) tree_index fields
     * field_at fields_share t_digest_fields (DOT _leaf_index) leaf_index fields
     * spacer fields_share 17 24 fields * spacer fields_share 36 40 fields)%logic.
Proof.
  intros. unfold fors_digest_in.
  unfold_data_at (data_at fields_share t_digest_fields _ fields).
  rewrite (field_at_data_at _ _ (DOT _fors_digest)). apply pred_ext; cancel.
Qed.

(* A number cut to its last bits, as the machine computes it. *)
Lemma last_bits : forall number bits, 0 <= number < 2 ^ 64 -> 0 <= bits < 64 ->
  Int64.modu (Int64.repr number) (Int64.shl (Int64.repr 1) (Int64.repr bits)) = Int64.repr (number mod 2 ^ bits).
Proof.
  intros number bits number_range bits_range. change (2 ^ 64) with Int64.modulus in number_range.
  assert (positive : 0 < 2 ^ bits) by (apply Z.pow_pos_nonneg; lia).
  assert (below : 2 ^ bits <= 2 ^ 63) by (apply Z.pow_le_mono_r; lia). change (2 ^ 63) with 9223372036854775808 in below.
  rewrite Int64.shl_mul_two_p, two_p_correct, (Int64.unsigned_repr bits), mul64_repr, Z.mul_1_l by rep_lia.
  unfold Int64.modu. rewrite !Int64.unsigned_repr by rep_lia. reflexivity.
Qed.

(* A pointer kept in a temporary, instead of the sum that gave it. *)
Ltac replace_place temporary place base :=
  match goal with |- context [temp temporary ?sum] =>
    replace sum with place
      by (destruct base; try contradiction; simpl; rewrite ?Ptrofs.add_assoc; reflexivity) end.

Lemma body_split_stateless_digest : semax_body Vprog ProgramStatelessDigest.Gprog f_shrincs_split_stateless_digest
  split_stateless_digest_spec.
Proof.
  start_function. rename H into digest_length.
  assert_PROP (field_compatible t_digest_fields [] fields /\ isptr digest_pointer) as places
    by (unfold bytes_at; entailer!).
  destruct places as [fits digest_somewhere].
  assert (fors_place : fors_digest_in fields = offset_val 0 fields)
    by (unfold fors_digest_in; rewrite field_address_offset by auto with field_compatible; reflexivity).
  change (data_at_ fields_share t_digest_fields fields)
    with (data_at fields_share t_digest_fields (Zrepeat Vundef 17, (Vundef, Vundef)) fields).
  rewrite digest_fields_cut. Intros.
  assert (fors_length : Zlength (fors_part digest) = 17) by (unfold fors_part; rewrite Zlength_sublist; lia).
  rewrite (bytes_cut_in_two digest_share digest 17) by lia. fold (fors_part digest). Intros.
  forward_call (fors_digest_in fields, digest_pointer, fields_share, digest_share, fors_part digest).
  { rewrite fors_length, fors_place. entailer!. }
  { rewrite fors_length. cancel. }
  gather_SEP (bytes_at digest_share (fors_part digest) _) (bytes_at digest_share (sublist 17 _ _) _).
  replace_SEP 0 (bytes_at digest_share digest digest_pointer).
  { entailer!. rewrite (bytes_cut_in_two digest_share digest 17 digest_pointer) by lia. apply derives_refl. }
  forward.
  replace_place _tree_index_bytes (offset_val 17 digest_pointer) digest_pointer.
  (* The index of the tree: five bytes, their last 36 bits. *)
  rewrite (bytes_cut_in_three digest_share digest 17 22) by lia. Intros.
  assert (tree_length : Zlength (sublist 17 22 digest) = 5) by (rewrite Zlength_sublist; lia).
  pose proof (number_of_bound (sublist 17 22 digest)) as tree_number_range. rewrite tree_length in tree_number_range.
  change (256 ^ 5) with 1099511627776 in tree_number_range.
  rewrite <- seq_assoc.
  forward_call (offset_val 17 digest_pointer, digest_share, sublist 17 22 digest).
  { rewrite tree_length. entailer!. }
  forward. forward.
  change (2 ^ 64) with 18446744073709551616 in *.
  gather_SEP (bytes_at digest_share (sublist 17 22 digest) _) (bytes_at digest_share (sublist 0 17 digest) _)
    (bytes_at digest_share (sublist 22 _ digest) _).
  replace_SEP 0 (bytes_at digest_share digest digest_pointer).
  { entailer!. rewrite (bytes_cut_in_three digest_share digest 17 22 digest_pointer) by lia. cancel. }
  forward.
  replace_place _leaf_index_bytes (offset_val 22 digest_pointer) digest_pointer.
  (* The index of the key pair: two bytes, their last 9 bits. *)
  rewrite (bytes_cut_in_three digest_share digest 22 24) by lia. Intros.
  assert (leaf_length : Zlength (sublist 22 24 digest) = 2) by (rewrite Zlength_sublist; lia).
  pose proof (number_of_bound (sublist 22 24 digest)) as leaf_number_range. rewrite leaf_length in leaf_number_range.
  change (256 ^ 2) with 65536 in leaf_number_range.
  rewrite <- seq_assoc.
  forward_call (offset_val 22 digest_pointer, digest_share, sublist 22 24 digest).
  { rewrite leaf_length. entailer!. }
  forward. forward.
  gather_SEP (bytes_at digest_share (sublist 22 24 digest) _) (bytes_at digest_share (sublist 0 22 digest) _)
    (bytes_at digest_share (sublist 24 _ digest) _).
  replace_SEP 0 (bytes_at digest_share digest digest_pointer).
  { entailer!. rewrite (bytes_cut_in_three digest_share digest 22 24 digest_pointer) by lia. cancel. }
  assert (tree_stored : Int64.modu (Int64.repr (number_of (sublist 17 22 digest)))
      (Int64.shl (Int64.repr (Int.signed (Int.repr 1)))
        (Int64.repr (Int.unsigned (Int.mul (Int.repr 9) (Int.sub (Int.repr 5) (Int.repr 1))))))
      = Int64.repr (tree_index_of digest))
    by (apply (last_bits (number_of (sublist 17 22 digest)) 36); [change (2 ^ 64) with 18446744073709551616 |]; lia).
  assert (leaf_range : 0 <= key_pair_of digest < 512) by (apply Z.mod_pos_bound; reflexivity).
  assert (leaf_stored : Int64.Z_mod_modulus (Int64.Z_mod_modulus (number_of (sublist 22 24 digest)) mod 512)
      = key_pair_of digest).
  { rewrite !Int64.Z_mod_modulus_eq, (Z.mod_small (number_of _)) by rep_lia. apply Z.mod_small.
    change (number_of (sublist 22 24 digest) mod 512) with (key_pair_of digest). rep_lia. }
  rewrite tree_stored, leaf_stored.
  unfold digest_fields_at. rewrite digest_fields_cut, <- (bytes_of_length fields_share (fors_part digest) 17) by exact fors_length.
  entailer!.
Qed.
