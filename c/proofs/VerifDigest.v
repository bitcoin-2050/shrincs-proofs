(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The end of an incremental SHA-256 (src/sha256_stream.h): the padding of FIPS 180-4, section 5.1.1, then the
   digest, section 6.2.2, step 4; and the hash of a message given in parts. *)

Require Import VST.floyd.proofauto.
From ShrincsC Require Import library.
From ShrincsProofsC Require Import SpecificationSha256 ProgramSha256 ProgramStream ProgramStandardLibrary HashFacts
  BigEndian VerifStream.
Local Open Scope Z_scope.

(* ---- Numbers written byte by byte ---- *)

(* The bytes written so far, then the cells not written yet. *)
Definition cells (written : list byte) (total : Z) : list val :=
  map Vubyte written ++ Zrepeat Vundef (total - Zlength written).

Lemma cells_step : forall written total next, Zlength written < total ->
  upd_Znth (Zlength written) (cells written total) (Vubyte next) = cells (written ++ [next]) total.
Proof. intros. unfold cells. rewrite map_app, Zlength_app. change (Zlength [next]) with 1. list_solve. Qed.

Lemma cells_none : forall total, cells [] total = Zrepeat Vundef total.
Proof. intros. unfold cells. rewrite Zlength_nil, Z.sub_0_r. reflexivity. Qed.

Lemma cells_full : forall written total, Zlength written = total -> cells written total = map Vubyte written.
Proof. intros. unfold cells. replace (total - Zlength written) with 0 by lia. apply app_nil_r. Qed.

Lemma body_write_be64 : semax_body Vprog Gprog f_shrincs_write_be64 write_be64_spec.
Proof.
  start_function.
  pose proof (big_endian_length 8 value) as all_length. change (Z.of_nat 8) with 8 in all_length.
  set (all := bytes_of (big_endian 8 value)) in *.
  forward_for_simple_bound 8 (EX index : Z,
    PROP ()
    LOCAL (temp _bytes pointer; temp _value (Vlong (Int64.repr value)))
    SEP (data_at bytes_share (tarray tuchar 8) (cells (sublist 0 index all) 8) pointer))%assert.
  - entailer!.
  - rename i into index, H0 into inside.
    assert (written_length : Zlength (sublist 0 index all) = index) by list_solve.
    forward.
    { entailer!. change (Int.unsigned Int64.iwordsize') with 64. lia. }
    match goal with |- context [upd_Znth _ _ ?stored] =>
      replace stored with (Vubyte (byte_of_number value (7 - index)))
        by (rewrite Int.zero_ext_idem, ?sub_repr, ?mul_repr, ?Int.unsigned_repr by (lia || rep_lia); symmetry; exact (byte_of_long value (7 - index) _ H ltac:(lia) eq_refl)) end.
    replace (upd_Znth index (cells (sublist 0 index all) 8) (Vubyte (byte_of_number value (7 - index))))
      with (cells (sublist 0 (index + 1) all) 8); [entailer! |].
    rewrite <- written_length at 2. rewrite cells_step by lia. f_equal.
    pose proof (Znth_big_endian 8 value index ltac:(lia)) as next_byte.
    change (Z.of_nat 8 - 1 - index) with (7 - index) in next_byte. fold all in next_byte. rewrite <- next_byte. list_solve.
  - rewrite sublist_same, cells_full by lia. rewrite (bytes_of_length bytes_share all 8) by exact all_length. entailer!.
Qed.

(* ---- The digest: the words of the state, byte by byte ---- *)

Definition words_of (hash : hash_words) : list int :=
  [word_a hash; word_b hash; word_c hash; word_d hash; word_e hash; word_f hash; word_g hash; word_h hash].

(* The bytes of the first `count` words of a state. *)
Definition first_words (hash : hash_words) (count : Z) : list byte :=
  bytes_of (flat_map (fun value => big_endian 4 (Int.unsigned value)) (sublist 0 count (words_of hash))).

Lemma one_more_word : forall hash count, 0 <= count < 8 ->
  let value := Int.unsigned (Znth count (words_of hash)) in
  first_words hash (count + 1)
  = first_words hash count ++ [byte_of_number value 3; byte_of_number value 2; byte_of_number value 1; byte_of_number value 0].
Proof.
  intros hash count inside value. unfold first_words.
  rewrite (sublist_split 0 count (count + 1)) by (change (Zlength (words_of hash)) with 8; lia).
  rewrite (sublist_len_1 count) by (change (Zlength (words_of hash)) with 8; lia).
  rewrite List.flat_map_app. unfold bytes_of at 1. rewrite map_app. f_equal.
  cbn [flat_map]. rewrite app_nil_r. fold (bytes_of (big_endian 4 (Int.unsigned (Znth count (words_of hash))))).
  rewrite big_endian_bytes. reflexivity.
Qed.

Lemma first_words_length : forall hash count, 0 <= count <= 8 -> Zlength (first_words hash count) = 4 * count.
Proof.
  intros hash count inside. unfold first_words, bytes_of. rewrite Zlength_map.
  assert (length_of_bytes : forall words, Zlength (flat_map (fun value => big_endian 4 (Int.unsigned value)) words)
    = 4 * Zlength words).
  { induction words as [| value words induction_hypothesis]; [reflexivity |].
    cbn [flat_map]. rewrite Zlength_app, Zlength_cons, induction_hypothesis. change (Zlength (big_endian 4 _)) with 4. lia. }
  rewrite length_of_bytes, Zlength_sublist by (change (Zlength (words_of hash)) with 8; lia). lia.
Qed.

(* Four stores in a row. *)
Lemma cells_four_steps : forall written total b0 b1 b2 b3 place, Zlength written = place -> place + 4 <= total ->
  upd_Znth (place + 3) (upd_Znth (place + 2) (upd_Znth (place + 1) (upd_Znth place (cells written total)
    (Vubyte b0)) (Vubyte b1)) (Vubyte b2)) (Vubyte b3) = cells (written ++ [b0; b1; b2; b3]) total.
Proof.
  intros. subst place. rewrite cells_step by lia.
  replace (written ++ [b0; b1; b2; b3]) with ((((written ++ [b0]) ++ [b1]) ++ [b2]) ++ [b3]) by (rewrite <- !app_assoc; reflexivity).
  assert (one : forall b : byte, Zlength [b] = 1) by reflexivity.
  rewrite <- (cells_step (((written ++ [b0]) ++ [b1]) ++ [b2])) by (rewrite !Zlength_app, !one; lia).
  rewrite <- (cells_step ((written ++ [b0]) ++ [b1])) by (rewrite !Zlength_app, !one; lia).
  rewrite <- (cells_step (written ++ [b0])) by (rewrite !Zlength_app, !one; lia).
  rewrite !Zlength_app, !one, <- !Z.add_assoc. reflexivity.
Qed.

Lemma body_state_to_digest : semax_body Vprog Gprog f_shrincs_state_to_digest state_to_digest_spec.
Proof.
  start_function.
  assert (words_length : Zlength (words_of hash) = 8) by reflexivity.
  assert (words_are : stored_words hash = map Vint (words_of hash)) by reflexivity.
  rewrite words_are. clear words_are.
  forward_for_simple_bound 8 (EX index : Z,
    PROP ()
    LOCAL (temp _digest digest; temp _state state_pointer)
    SEP (data_at digest_share (tarray tuchar 32) (cells (first_words hash index) 32) digest;
         data_at state_share t_state (map Vint (words_of hash)) state_pointer))%assert.
  - entailer!.
  - rename i into index, H into inside.
    pose proof (first_words_length hash index ltac:(lia)) as written_length.
    remember (words_of hash) as words eqn: words_are.
    forward.
    set (value := Znth index words).
    forward. forward. forward. forward.
    rewrite !Int.zero_ext_idem, (byte_of_word value 3 24), (byte_of_word value 2 16), (byte_of_word value 1 8),
      last_byte_of_word, cells_four_steps by lia.
    subst value words. rewrite <- one_more_word by lia.
    entailer!.
  - rewrite cells_full by (apply first_words_length; lia).
    assert (all_words : first_words hash 8 = bytes_of (digest_bytes hash)) by reflexivity.
    assert (all_length : Zlength (bytes_of (digest_bytes hash)) = 32) by reflexivity.
    rewrite all_words, (bytes_of_length digest_share _ 32) by exact all_length.
    entailer!.
Qed.

(* ---- The padding ---- *)

(* The padding of FIPS 180-4 after a message, as bytes: one byte 0x80, the zeros, the length in bits. *)
Definition zero_count (message : list byte) : Z := (119 - Zlength message mod 64) mod 64.

Definition padding_of (message : list byte) : list byte :=
  Byte.repr 128 :: Zrepeat Byte.zero (zero_count message) ++ bytes_of (big_endian 8 (8 * Zlength message)).

Lemma zero_count_range : forall message, 0 <= zero_count message < 64.
Proof. intros. apply Z.mod_pos_bound. lia. Qed.

Lemma padding_length : forall message, Zlength (padding_of message) = 9 + zero_count message.
Proof.
  intros. pose proof (zero_count_range message). unfold padding_of.
  rewrite Zlength_cons, Zlength_app, big_endian_length, Zlength_Zrepeat by lia. lia.
Qed.

Lemma byte_values_of_big_endian : forall count value, byte_values (bytes_of (big_endian count value)) = big_endian count value.
Proof.
  intros. unfold byte_values, bytes_of, big_endian. rewrite !map_map. apply map_ext. intros position.
  pose proof (Z.mod_pos_bound (value / 256 ^ Z.of_nat position) 256 ltac:(lia)).
  rewrite Z2Nat.id, Byte.unsigned_repr by rep_lia. reflexivity.
Qed.

(* The message and its padding are the padded message of the specification, a whole number of blocks. *)
Lemma padded_message : forall message,
  byte_values (message ++ padding_of message) = pad (byte_values message) /\
  Zlength (message ++ padding_of message) mod 64 = 0.
Proof.
  intros message. pose proof (Zlength_nonneg message). pose proof (Z.mod_pos_bound (Zlength message) 64 ltac:(lia)).
  split.
  - unfold padding_of, pad. rewrite byte_values_app. f_equal.
    change (Byte.repr 128 :: ?rest) with ([Byte.repr 128] ++ rest). rewrite !byte_values_app.
    change (byte_values [Byte.repr 128]) with [128%nat]. f_equal. f_equal.
    + unfold Zrepeat, byte_values. rewrite map_repeat. change (Z.to_nat (Byte.unsigned Byte.zero)) with 0%nat. f_equal.
      unfold zero_count. rewrite length_map, Zlength_correct.
      pose proof (Nat.mod_upper_bound (length message) 64 ltac:(lia)).
      apply Nat2Z.inj. rewrite Z2Nat.id by (apply Z.mod_pos_bound; lia).
      rewrite Nat2Z.inj_mod, Nat2Z.inj_sub, Nat2Z.inj_mod by lia. reflexivity.
    + rewrite byte_values_of_big_endian. unfold byte_values. rewrite length_map, Zlength_correct. reflexivity.
  - rewrite Zlength_app, padding_length. unfold zero_count.
    rewrite Z.add_assoc, Zplus_mod_idemp_r.
    pose proof (Z.div_mod (Zlength message) 64 ltac:(lia)).
    replace (Zlength message + 9 + (119 - Zlength message mod 64)) with ((Zlength message / 64 + 2) * 64) by lia.
    apply Z_mod_mult.
Qed.

Lemma body_stream_finalize : semax_body Vprog Gprog f_shrincs_stream_finalize stream_finalize_spec.
Proof.
  start_function. rename H into message_short.
  pose proof (Zlength_nonneg message) as message_nonnegative.
  pose proof (Z.mod_pos_bound (Zlength message) 64 ltac:(lia)) as waiting_range.
  pose proof (zero_count_range message) as zeros_range.
  unfold absorbed_at. Intros pending secrecy. rename H into pending_length, H0 into waiting_bytes.
  unfold stream_contents.
  forward. forward. forward. forward. forward.
  assert (zeros_word : Int64.modu (Int64.sub
      (Int64.repr (Int.unsigned (Int.add (Int.sub (Int.repr 64) (Int.repr 8)) (Int.repr 64))))
      (Int64.modu (Int64.add (Int64.repr (Zlength message mod 64)) (Int64.repr (Int.unsigned (Int.repr 1))))
        (Int64.repr (Int.unsigned (Int.repr 64))))) (Int64.repr (Int.unsigned (Int.repr 64)))
    = Int64.repr (zero_count message)).
  { change (Int.unsigned (Int.add (Int.sub (Int.repr 64) (Int.repr 8)) (Int.repr 64))) with 120.
    change (Int.unsigned (Int.repr 1)) with 1. change (Int.unsigned (Int.repr 64)) with 64.
    unfold Int64.modu. rewrite add64_repr, !Int64.unsigned_repr by rep_lia.
    pose proof (Z.mod_pos_bound (Zlength message mod 64 + 1) 64 ltac:(lia)).
    rewrite sub64_repr, Int64.unsigned_repr by rep_lia.
    f_equal. unfold zero_count. rewrite Zminus_mod_idemp_r. f_equal. lia. }
  assert (bits_word : Int64.mul (Int64.repr (Zlength message)) (Int64.repr (Int.unsigned (Int.repr 8)))
    = Int64.repr (8 * Zlength message)) by (rewrite mul64_repr; f_equal; change (Int.unsigned (Int.repr 8)) with 8; lia).
  rewrite zeros_word, bits_word.
  forward_call (v_padding, Tsh, Byte.zero, 72).
  rewrite (bytes_of_length Tsh (Zrepeat Byte.zero 72) 72) by reflexivity.
  forward.
  set (started := Byte.repr 128 :: Zrepeat Byte.zero 71).
  assert (started_length : Zlength started = 72) by reflexivity.
  assert (started_is : upd_Znth 0 (map Vubyte (Zrepeat Byte.zero 72)) (Vint (Int.zero_ext 8 (Int.repr 128)))
    = map Vubyte started) by reflexivity.
  rewrite started_is, <- (bytes_of_length Tsh started 72) by exact started_length.
  set (zeros := zero_count message) in *.
  rewrite (bytes_cut_in_three Tsh started (1 + zeros) (1 + zeros + 8)) by lia. Intros.
  assert (field_length : Zlength (sublist (1 + zeros) (1 + zeros + 8) started) = 8) by (rewrite Zlength_sublist; lia).
  sep_apply (bytes_to_overwrite Tsh (sublist (1 + zeros) (1 + zeros + 8) started) 8 (offset_val (1 + zeros) v_padding)
    field_length).
  forward_call (offset_val (1 + zeros) v_padding, Tsh, 8 * Zlength message).
  forward.
  pose proof (padding_length message) as all_length. fold zeros in all_length.
  assert (padding_is : padding_of message
    = sublist 0 (1 + zeros) started ++ bytes_of (big_endian 8 (8 * Zlength message))).
  { unfold padding_of, started. fold zeros. rewrite sublist_0_cons, Z.add_simpl_l, sublist_Zrepeat, Z.sub_0_r by lia.
    reflexivity. }
  assert (start_length : Zlength (sublist 0 (1 + zeros) started) = 1 + zeros) by (rewrite Zlength_sublist; lia).
  assert (padding_joined : bytes_at Tsh (sublist 0 (1 + zeros) started) v_padding
      * bytes_at Tsh (bytes_of (big_endian 8 (8 * Zlength message))) (offset_val (1 + zeros) v_padding)
    |-- part_at Tsh (padding_of message) v_padding).
  { rewrite part_with_bytes by lia. rewrite padding_is, bytes_at_app, start_length. apply derives_refl. }
  sep_apply padding_joined.
  sep_apply (stream_has_absorbed stream_share message pending secrecy stream pending_length waiting_bytes).
  forward_call (stream, engine_pointer, v_padding, stream_share, engine_share, Tsh, message, padding_of message, gv).
  { rewrite all_length. replace (9 + zeros) with (1 + zeros + 8) by lia. entailer!. }
  destruct (padded_message message) as [padded whole_blocks].
  unfold absorbed_at. Intros last_pending last_secrecy. rename H into last_length. clear H0.
  assert_PROP (field_compatible t_stream [] stream) as fits by entailer!.
  rewrite padded. unfold stream_contents. rewrite stream_cut. unfold other_fields. Intros.
  forward_call (digest, state_of stream, digest_share, stream_share, hash_blocks initial_hash (pad (byte_values message))).
  { place_of_a_field. }
  change (bytes_of (digest_bytes (hash_blocks initial_hash (pad (byte_values message))))) with (sha256_bytes message).
  rewrite whole_blocks.
  sep_apply (stream_closed stream_share (hash_blocks initial_hash (pad (byte_values message))) last_pending 0
    (Zlength (message ++ padding_of message)) last_secrecy stream).
  sep_apply (data_at_data_at_ stream_share t_stream (stream_contents (hash_blocks initial_hash (pad (byte_values message)))
    last_pending 0 (Zlength (message ++ padding_of message)) last_secrecy) stream).
  rewrite part_with_bytes by lia.
  assert (local_array : bytes_at Tsh (padding_of message) v_padding
      * bytes_at Tsh (sublist (1 + zeros + 8) (Zlength started) started) (offset_val (1 + zeros + 8) v_padding)
    |-- data_at_ Tsh (tarray tuchar 72) v_padding).
  { replace (1 + zeros + 8) with (Zlength (padding_of message)) by lia. rewrite <- bytes_at_app.
    apply bytes_to_overwrite. rewrite Zlength_app, Zlength_sublist by lia. lia. }
  sep_apply local_array.
  entailer!.
Qed.

(* ---- A message given in parts ---- *)

#[export] Instance inhabitant_message_part : Inhabitant message_part := (Vundef, Ews, []).

Lemma parts_at_app : forall first second, parts_at (first ++ second) = (parts_at first * parts_at second)%logic.
Proof.
  induction first as [| part others induction_hypothesis]; intros second; cbn [app parts_at].
  - rewrite emp_sepcon. reflexivity.
  - rewrite induction_hypothesis, sepcon_assoc. reflexivity.
Qed.

Lemma list_at_an_index : forall (element : Type) (default : Inhabitant element) (elements : list element) index,
  0 <= index < Zlength elements ->
  elements = sublist 0 index elements ++ [Znth index elements] ++ sublist (index + 1) (Zlength elements) elements.
Proof. intros. list_solve. Qed.

(* The parts before one, it, and those after it. *)
Lemma parts_cut : forall parts index, 0 <= index < Zlength parts ->
  parts_at parts
  = (parts_at (sublist 0 index parts)
     * part_at (part_share (Znth index parts)) (part_bytes (Znth index parts)) (part_pointer (Znth index parts))
     * parts_at (sublist (index + 1) (Zlength parts) parts))%logic.
Proof.
  intros parts index inside.
  rewrite (list_at_an_index _ _ parts index inside) at 1. rewrite !parts_at_app. cbn [parts_at]. rewrite sepcon_emp, sepcon_assoc. reflexivity.
Qed.

Lemma part_at_pointer : forall memory_share part pointer,
  part_at memory_share part pointer |-- !! (is_pointer_or_null pointer /\ Zlength part <= Int64.max_unsigned).
Proof.
  intros memory_share part pointer. destruct part as [| first others]; unfold part_at.
  - entailer!. rewrite Zlength_nil. rep_lia.
  - sep_apply (bytes_at_bound memory_share (first :: others) pointer). unfold bytes_at. entailer!.
Qed.

(* There are fewer elements than addresses. *)
Lemma count_bound : forall memory_share element count contents pointer, 1 <= sizeof element ->
  data_at memory_share (tarray element count) contents pointer |-- !! (count <= Int64.max_unsigned).
Proof.
  intros memory_share element count contents pointer some_size.
  assert_PROP (field_compatible (tarray element count) [] pointer) as fits by entailer!.
  apply prop_right. destruct pointer; try (destruct fits; contradiction). destruct fits as (_ & _ & inside & _).
  unfold size_compatible in inside. unfold sizeof in *.
  change (Ctypes.sizeof (tarray element count)) with (Ctypes.sizeof element * Z.max 0 count) in inside.
  pose proof (Ptrofs.unsigned_range i). change Int64.max_unsigned with (Ptrofs.modulus - 1). nia.
Qed.

(* The bytes of the first `count` parts. *)
Definition joined (parts : list message_part) (count : Z) : list byte := concat (map part_bytes (sublist 0 count parts)).

Lemma one_more_part : forall parts index, 0 <= index < Zlength parts ->
  joined parts (index + 1) = joined parts index ++ part_bytes (Znth index parts).
Proof.
  intros parts index inside. unfold joined.
  rewrite (sublist_split 0 index (index + 1)), (sublist_len_1 index) by lia.
  rewrite map_app, concat_app. cbn [map concat]. rewrite app_nil_r. reflexivity.
Qed.

(* The span the code reads is that of the part: VST writes its type in full. *)
Ltac read_span span_is :=
  match goal with |- context [@Znth ?type ?default ?index (map span_of ?parts)] =>
    change (@Znth type default index (map span_of parts)) with (@Znth (val * val) default index (map span_of parts));
    rewrite (span_is default) end; cbv beta iota.

Lemma body_sha256_of_parts : semax_body Vprog Gprog f_shrincs_sha256_of_parts sha256_of_parts_spec.
Proof.
  start_function. rename H into readable_parts, H0 into message_short.
  forward_call (v_stream, Tsh, gv).
  assert_PROP (Zlength parts <= Int64.max_unsigned) as parts_bound
    by (sep_apply (count_bound spans_share t_byte_span (Zlength parts) (map span_of parts) spans ltac:(simpl; lia));
        entailer!).
  forward_for_simple_bound (Zlength parts) (EX index : Z,
    PROP ()
    LOCAL (lvar _stream t_stream v_stream; gvars gv; temp _hashing engine_pointer; temp _parts spans;
           temp _part_count (Vlong (Int64.repr (Zlength parts))); temp _digest digest)
    SEP (absorbed_at Tsh (joined parts index) v_stream; engine_at engine_share engine_pointer;
         data_at spans_share (tarray t_byte_span (Zlength parts)) (map span_of parts) spans; parts_at parts;
         data_at_ digest_share (tarray tuchar 32) digest; constants_in_memory gv; initial_state_in_memory gv))%assert.
  - entailer!.
  - rename i into index, H into inside.
    rewrite (parts_cut parts index inside). Intros.
    set (part := Znth index parts) in *.
    assert_PROP (is_pointer_or_null (part_pointer part) /\ Zlength (part_bytes part) <= Int64.max_unsigned)
      as part_facts by (sep_apply (part_at_pointer (part_share part) (part_bytes part) (part_pointer part)); entailer!).
    destruct part_facts as [some_pointer part_bound].
    assert (span_is : forall default : Inhabitant (val * val),
      @Znth _ default index (map span_of parts) = (part_pointer part, Vlong (Int64.repr (Zlength (part_bytes part)))))
      by (intros; rewrite Znth_map by lia; reflexivity).
    assert (part_is_readable : readable_share (part_share part))
      by (rewrite Forall_Znth in readable_parts; apply readable_parts, inside).
    forward.
    { entailer!. read_span span_is. exact some_pointer. }
    read_span span_is.
    forward.
    { entailer!. read_span span_is. exact I. }
    read_span span_is.
    forward_call (v_stream, engine_pointer, part_pointer part, Tsh, engine_share, part_share part, joined parts index,
      part_bytes part, gv).
    subst part. rewrite <- one_more_part, (parts_cut parts index inside) by lia.
    entailer!.
  - assert (all_joined : joined parts (Zlength parts) = concat (map part_bytes parts))
      by (unfold joined; rewrite sublist_same by reflexivity; reflexivity).
    rewrite all_joined.
    forward_call (v_stream, engine_pointer, digest, Tsh, engine_share, digest_share, concat (map part_bytes parts), gv).
    entailer!.
Qed.
