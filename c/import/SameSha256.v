(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* SHA-256 as Rocq reads it from Lean, its words written bit by bit, against SHA-256 on the 32-bit integers of
   CompCert. *)

From Stdlib Require Import List ZArith Lia Bool.
From compcert Require Import Integers.
From ShrincsProofsC Require Import SpecificationSha256.
Require Import ImportSpecification SameNumbers SameSpecification.
Import ListNotations.
Local Open Scope nat_scope.

(* ---- A word given by its bits ---- *)

Definition word_of (value : Lean.Nat) : int := Int.repr (integer value).

(* The number that bits write, the last one written being the first of the word. *)
Definition written (bit : nat -> bool) (steps : list nat) (start : Z) : Z :=
  fold_left (fun value step => 2 * value + Z.b2z (bit (31 - step)%nat))%Z steps start.

Lemma written_next : forall bit steps step start,
  written bit (steps ++ [step]) start = (2 * written bit steps start + Z.b2z (bit (31 - step)%nat))%Z.
Proof. intros. unfold written. rewrite fold_left_app. reflexivity. Qed.

Lemma written_bit : forall bit count place, count <= 32 -> place < count ->
  Z.testbit (written bit (seq 0 count) 0) (Z.of_nat place) = bit (32 - count + place).
Proof.
  intros bit. induction count as [| count same]; intros place small inside; [lia |].
  rewrite seq_S, written_next. cbn [Nat.add]. rewrite Z.add_comm. destruct place as [| place].
  - rewrite Z.add_b2z_double_bit0. f_equal. lia.
  - rewrite Nat2Z.inj_succ, <- Z.div2_bits, Z.add_b2z_double_div2 by lia. rewrite same by lia. f_equal. lia.
Qed.

Lemma word_of_bits : forall (bit : Lean.Nat -> Lean.Nat) (bit' : nat -> bool),
  (forall place, number place < 32 -> number (bit place) = Nat.b2n (bit' (number place))) ->
  forall place, (0 <= place < 32)%Z -> Int.testbit (word_of (ShrincsProofs_Export_wordOfBits bit)) place = bit'
    (Z.to_nat place).
Proof.
  intros bit bit' same place inside.
  assert (value : integer (ShrincsProofs_Export_wordOfBits bit) = written bit' (seq 0 32) 0).
  { unfold ShrincsProofs_Export_wordOfBits, written.
    rewrite (same_foldl _ _ _ _ (fun value => integer value) number _
      (fun value step => 2 * value + Z.b2z (bit' (31 - step)%nat))%Z).
    - rewrite same_range. reflexivity.
    - intros held step. into_rocq. rewrite Nat2Z.inj_add, Nat2Z.inj_mul. rewrite same by (into_rocq; lia). into_rocq.
      destruct (bit' _); reflexivity. }
  unfold word_of. rewrite Int.testbit_repr by exact inside. rewrite value, <- (Z2Nat.id place) at 1 by lia.
  rewrite written_bit by lia. f_equal.
Qed.

Lemma bit_is : forall value place, number (ShrincsProofs_Export_bitOf value place)
  = Nat.b2n (Z.testbit (integer value) (Z.of_nat (number place))).
Proof.
  intros value place. unfold ShrincsProofs_Export_bitOf. into_rocq. apply Nat2Z.inj.
  rewrite Nat2Z.inj_mod, Nat2Z.inj_div, Nat2Z.inj_pow. change (Z.of_nat 2) with 2%Z.
  rewrite <- Z.testbit_spec' by lia. destruct (Z.testbit _ _); reflexivity.
Qed.

Lemma bit_of_word : forall value place, (0 <= place < 32)%Z ->
  Z.testbit (integer value) (Z.of_nat (Z.to_nat place)) = Int.testbit (word_of value) place.
Proof. intros. unfold word_of. rewrite Int.testbit_repr by assumption. rewrite Z2Nat.id by lia. reflexivity. Qed.

(* ---- The operations ---- *)

Lemma same_xor : forall x y, word_of (ShrincsProofs_Export_xorWords x y) = Int.xor (word_of x) (word_of y).
Proof.
  intros x y. apply Int.same_bits_eq. intros place inside. change Int.zwordsize with 32%Z in inside.
  rewrite Int.bits_xor by exact inside. unfold ShrincsProofs_Export_xorWords.
  rewrite (word_of_bits _ (fun place => xorb (Z.testbit (integer x) (Z.of_nat place)) (Z.testbit (integer y) (Z.of_nat
    place))));
    [rewrite !bit_of_word by exact inside; reflexivity | | exact inside].
  intros other _. into_rocq. rewrite !bit_is. destruct (Z.testbit _ _), (Z.testbit _ _); reflexivity.
Qed.

Lemma same_and : forall x y, word_of (ShrincsProofs_Export_andWords x y) = Int.and (word_of x) (word_of y).
Proof.
  intros x y. apply Int.same_bits_eq. intros place inside. change Int.zwordsize with 32%Z in inside.
  rewrite Int.bits_and by exact inside. unfold ShrincsProofs_Export_andWords.
  rewrite (word_of_bits _ (fun place => andb (Z.testbit (integer x) (Z.of_nat place)) (Z.testbit (integer y) (Z.of_nat
    place))));
    [rewrite !bit_of_word by exact inside; reflexivity | | exact inside].
  intros other _. into_rocq. rewrite !bit_is. destruct (Z.testbit _ _), (Z.testbit _ _); reflexivity.
Qed.

Lemma same_not : forall x, word_of (ShrincsProofs_Export_notWord x) = Int.not (word_of x).
Proof.
  intros x. apply Int.same_bits_eq. intros place inside. change Int.zwordsize with 32%Z in inside.
  rewrite Int.bits_not by exact inside. unfold ShrincsProofs_Export_notWord.
  rewrite (word_of_bits _ (fun place => negb (Z.testbit (integer x) (Z.of_nat place))));
    [rewrite !bit_of_word by exact inside; reflexivity | | exact inside].
  intros other _. into_rocq. rewrite !bit_is. destruct (Z.testbit _ _); reflexivity.
Qed.

Lemma same_rotation : forall x count, (integer count < 32)%Z ->
  word_of (ShrincsProofs_Export_rotateRight x count) = rotate_right (word_of x) (integer count).
Proof.
  intros x count small. apply Int.same_bits_eq. intros place inside. change Int.zwordsize with 32%Z in inside.
  unfold rotate_right. rewrite Int.bits_ror by exact inside. change Int.zwordsize with 32%Z.
  rewrite Int.unsigned_repr by (change Int.max_unsigned with 4294967295%Z; lia).
  unfold ShrincsProofs_Export_rotateRight.
  rewrite (word_of_bits _ (fun place => Z.testbit (integer x) (Z.of_nat ((place + number count) mod 32)))); [| | exact
    inside].
  - rewrite Nat2Z.inj_mod, Nat2Z.inj_add, Z2Nat.id by lia. change (Z.of_nat 32) with 32%Z.
    pose proof (Z.mod_pos_bound (place + integer count) 32 ltac:(lia)) as turned.
    unfold word_of. rewrite Int.testbit_repr by exact turned. reflexivity.
  - intros other _. rewrite bit_is. into_rocq. reflexivity.
Qed.

Lemma modulus_is : (2 ^ 32)%Z = Int.modulus.
Proof. reflexivity. Qed.

Lemma same_shift : forall x count, (integer count < 32)%Z ->
  word_of (ShrincsProofs_Export_shiftRight x count) = shift_right (word_of x) (integer count).
Proof.
  intros x count small. unfold shift_right. rewrite Int.shru_div_two_p.
  rewrite (Int.unsigned_repr (integer count)) by (change Int.max_unsigned with 4294967295%Z; lia).
  rewrite two_p_correct. unfold word_of at 1, ShrincsProofs_Export_shiftRight. into_rocq.
  rewrite Nat2Z.inj_div, Nat2Z.inj_mod, !Nat2Z.inj_pow. change (Z.of_nat 2) with 2%Z. change (Z.of_nat 32) with 32%Z.
  rewrite modulus_is. unfold word_of. rewrite Int.unsigned_repr_eq. reflexivity.
Qed.

Lemma same_word_add : forall x y, word_of (ShrincsProofs_Export_addWords x y) = Int.add (word_of x) (word_of y).
Proof.
  intros x y. unfold word_of, ShrincsProofs_Export_addWords. into_rocq.
  rewrite Nat2Z.inj_mod, Nat2Z.inj_add, Nat2Z.inj_pow. change (Z.of_nat 2) with 2%Z. change (Z.of_nat 32) with 32%Z.
  rewrite modulus_is. unfold Int.add. apply Int.eqm_samerepr. eapply Int.eqm_trans.
  - apply Int.eqm_sym. apply Zbits.eqmod_mod. reflexivity.
  - apply Int.eqm_add; apply Int.eqm_unsigned_repr.
Qed.

Ltac words_into_rocq :=
  rewrite ?same_xor, ?same_and, ?same_not, ?same_word_add;
  rewrite ?same_rotation by (into_rocq; lia); rewrite ?same_shift by (into_rocq; lia).

Lemma same_choose : forall x y z, word_of (ShrincsProofs_Export_choose x y z) = choose (word_of x) (word_of y) (word_of
    z).
Proof. intros. unfold ShrincsProofs_Export_choose, choose. rewrite same_xor, !same_and, same_not. reflexivity. Qed.

Lemma same_majority : forall x y z,
  word_of (ShrincsProofs_Export_majority x y z) = majority (word_of x) (word_of y) (word_of z).
Proof. intros. unfold ShrincsProofs_Export_majority, majority. rewrite !same_xor, !same_and. reflexivity. Qed.

Lemma same_big_sigma_0 : forall x, word_of (ShrincsProofs_Export_bigSigma0 x) = big_sigma_0 (word_of x).
Proof.
  intros. unfold ShrincsProofs_Export_bigSigma0. rewrite !same_xor, !same_rotation by reflexivity. reflexivity.
Qed.
Lemma same_big_sigma_1 : forall x, word_of (ShrincsProofs_Export_bigSigma1 x) = big_sigma_1 (word_of x).
Proof.
  intros. unfold ShrincsProofs_Export_bigSigma1. rewrite !same_xor, !same_rotation by reflexivity. reflexivity.
Qed.
Lemma same_small_sigma_0 : forall x, word_of (ShrincsProofs_Export_smallSigma0 x) = small_sigma_0 (word_of x).
Proof.
  intros. unfold ShrincsProofs_Export_smallSigma0. rewrite !same_xor, !same_rotation, same_shift by reflexivity.
  reflexivity.
Qed.
Lemma same_small_sigma_1 : forall x, word_of (ShrincsProofs_Export_smallSigma1 x) = small_sigma_1 (word_of x).
Proof.
  intros. unfold ShrincsProofs_Export_smallSigma1. rewrite !same_xor, !same_rotation, same_shift by reflexivity.
  reflexivity.
Qed.

Lemma word_is : forall value, word_of value = Int.repr (integer value).
Proof. reflexivity. Qed.

(* From here on the operations are known by these facts: nothing has to compute them. *)
Opaque ShrincsProofs_Export_addWords ShrincsProofs_Export_choose ShrincsProofs_Export_majority
  ShrincsProofs_Export_bigSigma0
  ShrincsProofs_Export_bigSigma1 ShrincsProofs_Export_smallSigma0 ShrincsProofs_Export_smallSigma1 word_of.

(* ---- The constants, digit by digit ---- *)

Definition number_of_digits (digits : list nat) : Z := fold_left (fun value digit => 16 * value + Z.of_nat digit)%Z
    digits 0%Z.

Lemma same_digits : forall digits, integer (ShrincsProofs_Export_hexNumber digits) = number_of_digits (numbers digits).
Proof.
  intros digits. unfold ShrincsProofs_Export_hexNumber, number_of_digits.
  apply (same_foldl _ _ _ _ (fun value => integer value) number _ (fun value digit => 16 * value + Z.of_nat digit)%Z).
  intros held digit. into_rocq. rewrite Nat2Z.inj_add, Nat2Z.inj_mul. reflexivity.
Qed.

Lemma word_of_digits : forall digits, word_of (ShrincsProofs_Export_hexNumber digits) = Int.repr (number_of_digits
    (numbers digits)).
Proof. intros. rewrite word_is, same_digits. reflexivity. Qed.

Abbreviation words := (list_of word_of).

Lemma same_constants : words ShrincsProofs_Export_roundConstants = round_constants.
Proof.
  unfold ShrincsProofs_Export_roundConstants.
  rewrite (same_map _ _ _ _ numbers word_of _ (fun digits => Int.repr (number_of_digits digits))) by apply
    word_of_digits.
  unfold round_constants. rewrite <- (map_map number_of_digits Int.repr). apply f_equal. vm_compute. reflexivity.
Qed.

Definition hash_of (hash : ShrincsProofs_Export_Words) : hash_words :=
  HashWords (word_of (ShrincsProofs_Export_Words_a hash)) (word_of (ShrincsProofs_Export_Words_b hash))
    (word_of (ShrincsProofs_Export_Words_c hash)) (word_of (ShrincsProofs_Export_Words_d hash))
    (word_of (ShrincsProofs_Export_Words_e hash)) (word_of (ShrincsProofs_Export_Words_f hash))
    (word_of (ShrincsProofs_Export_Words_g hash)) (word_of (ShrincsProofs_Export_Words_h hash)).

Lemma hash_of_words : forall a b c d e f g h, hash_of (ShrincsProofs_Export_Words_mk a b c d e f g h)
  = HashWords (word_of a) (word_of b) (word_of c) (word_of d) (word_of e) (word_of f) (word_of g) (word_of h).
Proof. reflexivity. Qed.

Lemma same_initial_hash : hash_of ShrincsProofs_Export_initialHash = initial_hash.
Proof. unfold ShrincsProofs_Export_initialHash. rewrite hash_of_words, !word_of_digits. reflexivity. Qed.

(* ---- The schedule and the rounds ---- *)

Lemma same_word_at : forall schedule place,
  word_of (ShrincsProofs_Export_wordAt schedule place) = nth (number place) (words schedule) Int.zero.
Proof.
  induction schedule as [| first others same]; intros place; [destruct (number place); reflexivity |].
  destruct place as [| place]; [reflexivity | exact (same place)].
Qed.

Lemma same_next_word : forall schedule,
  word_of (ShrincsProofs_Export_nextScheduleWord schedule) = next_schedule_word (words schedule).
Proof.
  intros schedule. unfold ShrincsProofs_Export_nextScheduleWord, next_schedule_word. cbv zeta.
  rewrite !same_word_add, same_small_sigma_1, same_small_sigma_0, !same_word_at. into_rocq.
  rewrite (same_length _ _ word_of). reflexivity.
Qed.

Lemma append_words_is : forall first second, words (HAppend_hAppend_inst7 _ _ _
    (instHAppendOfAppend_inst1 (List_inst1 Lean.Nat) (List_instAppend_inst1 Lean.Nat)) first second) = words first ++
      words second.
Proof. exact (same_append _ _ word_of). Qed.

Lemma same_schedule : forall block_words count,
  words (ShrincsProofs_Export_schedule block_words count) = schedule (words block_words) (number count).
Proof.
  intros block_words count. induction count as [| count same]; [reflexivity |].
  change (ShrincsProofs_Export_schedule block_words (Lean.Nat_succ count)) with
    (HAppend_hAppend_inst7 _ _ _ (instHAppendOfAppend_inst1 (List_inst1 Lean.Nat) (List_instAppend_inst1 Lean.Nat))
      (ShrincsProofs_Export_schedule block_words count)
      (List_cons_inst1 _ (ShrincsProofs_Export_nextScheduleWord (ShrincsProofs_Export_schedule block_words count))
        (List_nil_inst1 _))).
  rewrite append_words_is, same. cbn [list_of number schedule]. rewrite same_next_word, same. reflexivity.
Qed.

Lemma same_first_sum : forall h e f g constant word,
  word_of (ShrincsProofs_Export_addWords (ShrincsProofs_Export_addWords (ShrincsProofs_Export_addWords
    (ShrincsProofs_Export_addWords h (ShrincsProofs_Export_bigSigma1 e)) (ShrincsProofs_Export_choose e f g)) constant)
      word)
  = Int.add (Int.add (Int.add (Int.add (word_of h) (big_sigma_1 (word_of e)))
      (choose (word_of e) (word_of f) (word_of g))) (word_of constant)) (word_of word).
Proof. intros. rewrite !same_word_add, same_big_sigma_1, same_choose. reflexivity. Qed.

Lemma same_second_sum : forall a b c,
  word_of (ShrincsProofs_Export_addWords (ShrincsProofs_Export_bigSigma0 a) (ShrincsProofs_Export_majority a b c))
  = Int.add (big_sigma_0 (word_of a)) (majority (word_of a) (word_of b) (word_of c)).
Proof. intros. rewrite same_word_add, same_big_sigma_0, same_majority. reflexivity. Qed.

Lemma same_round_of_words : forall a b c d e f g h constant word,
  hash_of (ShrincsProofs_Export_round (ShrincsProofs_Export_Words_mk a b c d e f g h) constant word)
  = round (HashWords (word_of a) (word_of b) (word_of c) (word_of d) (word_of e) (word_of f) (word_of g) (word_of h))
      (word_of constant) (word_of word).
Proof.
  intros. unfold round. cbn [word_a word_b word_c word_d word_e word_f word_g word_h]. cbv zeta.
  rewrite <- (same_first_sum h e f g constant word), <- (same_second_sum a b c), <- !same_word_add. reflexivity.
Qed.

Lemma same_round : forall hash constant word,
  hash_of (ShrincsProofs_Export_round hash constant word) = round (hash_of hash) (word_of constant) (word_of word).
Proof. intros hash constant word. exact (same_round_of_words _ _ _ _ _ _ _ _ constant word). Qed.

Lemma same_rounds : forall constants hash scheduled,
  hash_of (ShrincsProofs_Export_rounds hash constants scheduled)
  = fold_left (fun words constant_and_word => round words (Datatypes.fst constant_and_word) (Datatypes.snd
    constant_and_word))
      (combine (words constants) (words scheduled)) (hash_of hash).
Proof.
  induction constants as [| constant constants same]; intros hash scheduled; [reflexivity |].
  destruct scheduled as [| word scheduled]; [reflexivity |].
  cbn [list_of combine fold_left Datatypes.fst Datatypes.snd].
  rewrite <- same_round. exact (same (ShrincsProofs_Export_round hash constant word) scheduled).
Qed.

Lemma same_sum_of_hashes : forall first second, hash_of (ShrincsProofs_Export_addHashes first second)
  = let left := hash_of first in let right := hash_of second in
    HashWords (Int.add (word_a left) (word_a right)) (Int.add (word_b left) (word_b right))
      (Int.add (word_c left) (word_c right)) (Int.add (word_d left) (word_d right))
      (Int.add (word_e left) (word_e right)) (Int.add (word_f left) (word_f right))
      (Int.add (word_g left) (word_g right)) (Int.add (word_h left) (word_h right)).
Proof. intros. unfold ShrincsProofs_Export_addHashes. rewrite hash_of_words, !same_word_add. reflexivity. Qed.

Lemma same_compress : forall hash block_words,
  hash_of (ShrincsProofs_Export_compress hash block_words) = compress (hash_of hash) (words block_words).
Proof.
  intros hash block_words. unfold ShrincsProofs_Export_compress, compress, rounds. rewrite same_sum_of_hashes. cbv zeta.
  rewrite same_rounds, same_constants, same_schedule. into_rocq. reflexivity.
Qed.

(* ---- Bytes, words and blocks ---- *)

Lemma same_word_of_bytes : forall bytes, word_of (ShrincsProofs_Export_wordOfBytes bytes) = word_of_bytes (numbers
    bytes).
Proof.
  intros bytes. rewrite word_is. unfold ShrincsProofs_Export_wordOfBytes, word_of_bytes. into_rocq.
  rewrite Nat2Z.inj_mod, Nat2Z.inj_pow, same_from_bytes. change (Z.of_nat 2) with 2%Z. change (Z.of_nat 32) with 32%Z.
  rewrite modulus_is. apply Int.eqm_samerepr, Int.eqm_sym, Zbits.eqmod_mod. reflexivity.
Qed.

Lemma same_pieces : forall size count elements,
  list_of numbers (ShrincsProofs_Spec_Sha256_pieces Lean.Nat size elements count)
  = pieces (number size) (numbers elements) (number count).
Proof.
  intros size. induction count as [| count same]; intros elements; [reflexivity |].
  cbn [number pieces]. rewrite <- same_take, <- same_drop, <- same. reflexivity.
Qed.

Lemma same_pad : forall message, numbers (ShrincsProofs_Spec_Sha256_pad message) = pad (numbers message).
Proof.
  intros message. unfold ShrincsProofs_Spec_Sha256_pad, pad. into_rocq. rewrite same_big_endian, same_replicate.
  into_rocq.
  rewrite (same_length _ _ number), Nat2Z.inj_mul, <- !app_assoc. reflexivity.
Qed.

Lemma same_hash_blocks : forall start padded,
  hash_of (ShrincsProofs_Export_hashBlocks start padded) = hash_blocks (hash_of start) (numbers padded).
Proof.
  intros start padded. unfold ShrincsProofs_Export_hashBlocks, hash_blocks.
  rewrite (same_foldl _ _ _ _ hash_of numbers _ (fun hash block => compress hash (block_words block))).
  - rewrite same_pieces. into_rocq. rewrite (same_length _ _ number). reflexivity.
  - intros held block. rewrite same_compress. f_equal. unfold block_words.
    rewrite (same_map _ _ _ _ numbers word_of _ word_of_bytes) by apply same_word_of_bytes.
    rewrite same_pieces. reflexivity.
Qed.

(* Four bytes depend on the word alone. *)
Lemma four_bytes_of_a_word : forall value, big_endian 4 (integer value) = big_endian 4 (Int.unsigned (word_of value)).
Proof.
  intros value. rewrite word_is, Int.unsigned_repr_eq. unfold big_endian. apply map_ext_in. intros place inside.
  apply in_rev, in_seq in inside. f_equal. change Int.modulus with (256 ^ 4)%Z.
  replace (256 ^ 4)%Z with (256 ^ Z.of_nat place * (256 * 256 ^ (3 - Z.of_nat place)))%Z
    by (rewrite <- Z.pow_succ_r, <- Z.pow_add_r by lia; f_equal; lia).
  rewrite Z.rem_mul_r by (first [apply Z.pow_nonzero; lia | apply Z.mul_pos_pos; [lia | apply Z.pow_pos_nonneg; lia]]).
  rewrite Z.mul_comm, Z.add_comm, Z.div_add_l by (apply Z.pow_nonzero; lia).
  rewrite (Z.div_small (integer value mod _)) by (apply Z.mod_pos_bound, Z.pow_pos_nonneg; lia). rewrite Z.add_0_r.
  rewrite Z.rem_mul_r by (first [lia | apply Z.pow_pos_nonneg; lia]).
  rewrite Z.mul_comm, Z.mod_add by lia. rewrite Z.mod_mod by lia. reflexivity.
Qed.

Lemma same_digest : forall hash, numbers (ShrincsProofs_Export_digestBytes hash) = digest_bytes (hash_of hash).
Proof.
  intros hash. unfold ShrincsProofs_Export_digestBytes, digest_bytes. rewrite same_flatten, flat_map_concat_map.
  f_equal.
  cbn [hash_of word_a word_b word_c word_d word_e word_f word_g word_h map].
  rewrite <- !four_bytes_of_a_word.
  rewrite (same_map _ _ _ _ (fun value => value) numbers _ (fun value => big_endian 4 (integer value))) by (intros;
    apply same_big_endian).
  reflexivity.
Qed.

Theorem same_sha256 : forall message, numbers (ShrincsProofs_Export_sha256 message) = sha256 (numbers message).
Proof.
  intros message. unfold ShrincsProofs_Export_sha256, sha256.
  rewrite same_digest, same_hash_blocks, same_initial_hash, same_pad.
  reflexivity.
Qed.
