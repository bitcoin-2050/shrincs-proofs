(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The specification that Lean proves the Rust against, as Rocq reads it, and the one that the C is proved against: the
   same function. *)

From Stdlib Require Import List ZArith Lia Bool.
From compcert Require Import Integers.
From ShrincsProofsC Require Import SpecificationBase2b SpecificationIndexes SpecificationSha256 SpecificationAddresses
  SpecificationHashes SpecificationStateful SpecificationStateless SpecificationVerify.
Require Import ImportSpecification SameNumbers.
Import ListNotations.
Local Open Scope nat_scope.

(* ---- The operations as Lean writes them, through its classes ---- *)

Lemma literal_is : forall value, number (OfNat_ofNat_inst1 Lean.Nat value (instOfNatNat value)) = number value.
Proof. reflexivity. Qed.
Lemma add_is : forall x y, number (HAdd_hAdd_inst7 _ _ _ (instHAdd_inst1 Lean.Nat instAddNat) x y) = number x + number
    y.
Proof. exact same_add. Qed.
Lemma mul_is : forall x y, number (HMul_hMul_inst7 _ _ _ (instHMul_inst1 Lean.Nat instMulNat) x y) = number x * number
    y.
Proof. exact same_mul. Qed.
Lemma sub_is : forall x y, number (HSub_hSub_inst7 _ _ _ (instHSub_inst1 Lean.Nat instSubNat) x y) = number x - number
    y.
Proof. exact same_sub. Qed.
Lemma div_is : forall x y, number (HDiv_hDiv_inst7 _ _ _ (instHDiv_inst1 Lean.Nat Nat_instDiv) x y) = number x / number
    y.
Proof. exact same_div. Qed.
Lemma mod_is : forall x y, 0 < number y ->
  number (HMod_hMod_inst7 _ _ _ (instHMod_inst1 Lean.Nat Nat_instMod) x y) = number x mod number y.
Proof. exact same_mod. Qed.
Lemma pow_is : forall x y,
  number (HPow_hPow_inst7 _ _ _ (instHPow_inst3 Lean.Nat Lean.Nat (instPowNat_inst1 Lean.Nat instNatPowNat)) x y) =
    number x ^ number y.
Proof. exact same_pow. Qed.
Lemma append_is : forall first second, numbers (HAppend_hAppend_inst7 _ _ _
    (instHAppendOfAppend_inst1 (List_inst1 Lean.Nat) (List_instAppend_inst1 Lean.Nat)) first second) = numbers first ++
      numbers second.
Proof. exact (same_append _ _ number). Qed.

(* A literal of Lean, or a constant it names, replaced by the number of Rocq it is. *)
Ltac numeral closed := let value := eval vm_compute in (number closed) in change (number closed) with value.
Ltac numerals :=
  repeat match goal with
  | |- context [number (OfNat_ofNat_inst1 Lean.Nat ?value (instOfNatNat ?value))] =>
      numeral (OfNat_ofNat_inst1 Lean.Nat value (instOfNatNat value))
  | |- context [number ?constant] => is_const constant; numeral constant
  end.
Ltac into_rocq :=
  repeat first [rewrite add_is | rewrite mul_is | rewrite sub_is | rewrite div_is | rewrite pow_is | rewrite append_is
    | rewrite mod_is by (numerals; first [lia | rewrite ?pow_is; numerals; apply Nat.neq_0_lt_0, Nat.pow_nonzero;
      lia])];
  numerals.

(* ---- base_2b ---- *)

Lemma same_byte_at : forall bytes place, number (ShrincsProofs_Spec_byteAt bytes place) = byte_at (numbers bytes)
    (number place).
Proof.
  induction bytes as [| first others same]; intros place; [reflexivity |]. destruct place as [| place]; [reflexivity |].
  exact (same place).
Qed.

Lemma same_bit_at : forall bytes place, number (ShrincsProofs_Spec_bitAt bytes place) = bit_at (numbers bytes) (number
    place).
Proof.
  intros bytes place. unfold ShrincsProofs_Spec_bitAt, bit_at. into_rocq. rewrite same_byte_at. into_rocq. reflexivity.
Qed.

(* The same number, as an integer of Rocq. *)
Abbreviation integer value := (Z.of_nat (number value)).

Lemma same_bits_value : forall bytes start width,
  number (ShrincsProofs_Spec_bitsValue bytes start width) = bits_value (numbers bytes) (number start) (number width).
Proof.
  intros bytes start width. unfold ShrincsProofs_Spec_bitsValue, bits_value.
  rewrite (same_foldl _ _ _ _ number number _ (fun value offset => 2 * value + bit_at (numbers bytes) (number start +
    offset))).
  - rewrite same_range. reflexivity.
  - intros held offset. into_rocq. rewrite same_bit_at. into_rocq. reflexivity.
Qed.

Lemma same_base2b : forall bytes bits count,
  numbers (ShrincsProofs_Spec_base2b bytes bits count) = base2b (numbers bytes) (number bits) (number count).
Proof.
  intros bytes bits count. unfold ShrincsProofs_Spec_base2b, base2b.
  rewrite (same_map _ _ _ _ number number _ (fun index => bits_value (numbers bytes) (index * number bits) (number
    bits))).
  - rewrite same_range. reflexivity.
  - intros index. rewrite same_bits_value. into_rocq. reflexivity.
Qed.

(* ---- The checksum of WOTS-TW and the sum of WOTS+C ---- *)

Lemma same_index_sum : forall indexes, number (ShrincsProofs_Spec_indexSum indexes) = index_sum (numbers indexes).
Proof.
  intros indexes. unfold ShrincsProofs_Spec_indexSum, index_sum.
  apply (same_foldl _ _ _ _ number number _ (fun total index => total + index)). intros. into_rocq. reflexivity.
Qed.

Lemma same_message_indexes : forall message,
  numbers (ShrincsProofs_Spec_wotsTwMessageToIndexes message) = wots_tw_message_to_indexes (numbers message).
Proof.
  intros message. unfold ShrincsProofs_Spec_wotsTwMessageToIndexes, wots_tw_message_to_indexes. cbv zeta. into_rocq.
  rewrite same_base2b. f_equal. set (indexes := base2b _ _ _).
  erewrite same_map; [rewrite same_reverse, same_range; reflexivity |].
  intros shift. into_rocq. rewrite same_index_sum, same_base2b. into_rocq. reflexivity.
Qed.

(* ---- Bytes of a number, and the number of bytes ---- *)

Lemma same_big_endian : forall count value,
  numbers (ShrincsProofs_Spec_Sha256_bigEndian count value) = big_endian (number count) (integer value).
Proof.
  intros count value. unfold ShrincsProofs_Spec_Sha256_bigEndian, big_endian.
  erewrite same_map; [rewrite same_reverse, same_range; reflexivity |].
  intros place. cbv beta. into_rocq. rewrite <- (Nat2Z.id (_ mod 256)). f_equal.
  rewrite Nat2Z.inj_mod, Nat2Z.inj_div, Nat2Z.inj_pow. reflexivity.
Qed.

Lemma same_from_bytes : forall bytes, integer (ShrincsProofs_Spec_fromBytes bytes) = from_bytes (numbers bytes).
Proof.
  intros bytes. unfold ShrincsProofs_Spec_fromBytes, from_bytes.
  apply (same_foldl _ _ _ _ (fun value => integer value) number _ (fun value byte => 256 * value + Z.of_nat byte)%Z).
  intros held byte. into_rocq. rewrite Nat2Z.inj_add, Nat2Z.inj_mul. reflexivity.
Qed.

Lemma same_slice : forall bytes first last,
  numbers (ShrincsProofs_Spec_slice bytes first last) = slice (numbers bytes) (number first) (number last).
Proof. intros. unfold ShrincsProofs_Spec_slice, slice. rewrite same_take, same_drop, sub_is. reflexivity. Qed.

Lemma same_zeros : forall count, numbers (ShrincsProofs_Spec_zeros count) = zeros (number count).
Proof. intros. unfold ShrincsProofs_Spec_zeros, zeros. rewrite same_replicate. reflexivity. Qed.

(* ---- Addresses ---- *)

Lemma same_address : forall height index address_type word1 word2 word3,
  numbers (ShrincsProofs_Spec_packAddress height index address_type word1 word2 word3)
  = pack_address (integer height) (integer index) (integer address_type) (integer word1) (integer word2) (integer
    word3).
Proof.
  intros. unfold ShrincsProofs_Spec_packAddress, pack_address. into_rocq. rewrite !same_big_endian. into_rocq.
  reflexivity.
Qed.
