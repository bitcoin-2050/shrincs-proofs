(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The addresses the C writes (src/address.h) are the 22 bytes of BIP 363. *)

Require Import VST.floyd.proofauto.
From ShrincsC Require Import library.
From ShrincsProofsC Require Import SpecificationSha256 SpecificationAddresses ProgramSha256 ProgramStandardLibrary
  ProgramStream ProgramTweakable BigEndian Words Cells.
Local Open Scope Z_scope.

Lemma bytes_of_app : forall first second, bytes_of (first ++ second) = bytes_of first ++ bytes_of second.
Proof. intros. apply map_app. Qed.

Lemma big_endian_4 : forall value,
  bytes_of (big_endian 4 value)
  = [byte_of_number value 3; byte_of_number value 2; byte_of_number value 1; byte_of_number value 0].
Proof. intros. rewrite big_endian_bytes. reflexivity. Qed.

Lemma body_write_be32 : semax_body Vprog Gprog f_shrincs_write_be32 write_be32_spec.
Proof.
  start_function.
  forward. forward. forward. forward.
  rewrite !Int.zero_ext_idem, (byte_of_word value 3 24), (byte_of_word value 2 16), (byte_of_word value 1 8),
    last_byte_of_word by lia.
  rewrite (bytes_of_length bytes_share _ 4) by (apply (big_endian_length 4)).
  rewrite big_endian_4. entailer!.
Qed.

(* A byte alone. *)
Lemma one_byte : forall value, 0 <= value < 256 -> bytes_of (big_endian 1 value) = [Byte.repr value].
Proof.
  intros value small. rewrite big_endian_bytes. cbn. unfold byte_of_number.
  rewrite Z.div_1_r, Z.mod_small by lia. reflexivity.
Qed.

Lemma pack_address_bytes : forall height index address_type word1 word2 word3,
  0 <= height < 256 -> 0 <= address_type < 256 ->
  bytes_of (pack_address height index address_type word1 word2 word3)
  = [Byte.repr height] ++ bytes_of (big_endian 8 index) ++ [Byte.repr address_type] ++ bytes_of (big_endian 4 word1)
    ++ bytes_of (big_endian 4 word2) ++ bytes_of (big_endian 4 word3).
Proof. intros. unfold pack_address. rewrite !bytes_of_app, !one_byte by assumption. reflexivity. Qed.

Lemma pack_address_length : forall height index address_type word1 word2 word3,
  Zlength (bytes_of (pack_address height index address_type word1 word2 word3)) = 22.
Proof. intros. unfold pack_address. rewrite !bytes_of_app, !Zlength_app, !big_endian_length. reflexivity. Qed.

(* A small value stored on one byte is that byte. *)
Lemma stored_byte : forall value, 0 <= value < 256 -> Vint (Int.zero_ext 8 (Int.repr value)) = Vubyte (Byte.repr value).
Proof.
  intros value small. rewrite zero_extend_byte by lia. unfold Vubyte. rewrite Byte.unsigned_repr by rep_lia. reflexivity.
Qed.

Lemma body_address_write : semax_body Vprog Gprog f_shrincs_address_write address_write_spec.
Proof.
  start_function. rename H into height_range, H0 into index_range, H1 into type_range. unfold prefix_at.
  change (data_at_ address_share t_address address) with (data_at address_share t_address (Zrepeat Vundef 22) address).
  forward.
  { entailer!. rep_lia. }
  forward.
  forward.
  rewrite stored_byte by lia.
  change (upd_Znth 0 (Zrepeat Vundef 22) (Vubyte (Byte.repr height)))
    with (map Vubyte [Byte.repr height] ++ Zrepeat Vundef (22 - 1)).
  rewrite address_is_its_bytes, bytes_then_cells by (reflexivity || lia).
  rewrite (empty_cells_cut _ 8 (22 - 1)) by lia. Intros.
  forward_call (offset_val 1 address, address_share, index).
  { entailer!. }
  assert (index_length : Zlength (bytes_of (big_endian 8 index)) = 8) by (apply (big_endian_length 8)).
  set (index_bytes := bytes_of (big_endian 8 index)) in *.
  assert (front_length : Zlength ([Byte.repr height] ++ index_bytes) = 9) by (rewrite Zlength_app, index_length; reflexivity).
  assert (front_joined : bytes_at address_share [Byte.repr height] address
      * bytes_at address_share index_bytes (offset_val 1 address)
      * data_at_ address_share (tarray tuchar (22 - 1 - 8)) (offset_val 8 (offset_val 1 address))
    |-- data_at address_share t_address (map Vubyte ([Byte.repr height] ++ index_bytes) ++ Zrepeat Vundef (22 - 9)) address).
  { rewrite address_is_its_bytes, bytes_then_cells by (exact front_length || lia).
    rewrite bytes_at_app, offset_offset_val. apply derives_refl. }
  sep_apply front_joined. clear front_joined.
  forward.
  rewrite Int.zero_ext_idem, stored_byte by lia.
  set (front := [Byte.repr height] ++ index_bytes) in *.
  assert (typed : upd_Znth 9 (map Vubyte front ++ Zrepeat Vundef (22 - 9)) (Vubyte (Byte.repr address_type))
    = map Vubyte (front ++ [Byte.repr address_type]) ++ Zrepeat Vundef (22 - 10)).
  { rewrite map_app. list_solve. }
  rewrite typed. clear typed.
  assert (typed_length : Zlength (front ++ [Byte.repr address_type]) = 10) by (rewrite Zlength_app, front_length; reflexivity).
  rewrite address_is_its_bytes, bytes_then_cells by (exact typed_length || lia).
  rewrite (empty_cells_cut _ 4 (22 - 10)) by lia. rewrite (empty_cells_cut _ 4 (22 - 10 - 4)) by lia.
  rewrite !offset_offset_val. Intros.
  forward_call (offset_val 10 address, address_share, word1).
  { entailer!. }
  forward_call (offset_val 14 address, address_share, word2).
  { entailer!. }
  forward_call (offset_val 18 address, address_share, word3).
  { entailer!. }
  assert (all_bytes : bytes_of (pack_address height index address_type (Int.unsigned word1) (Int.unsigned word2)
      (Int.unsigned word3))
    = (front ++ [Byte.repr address_type]) ++ bytes_of (big_endian 4 (Int.unsigned word1))
      ++ bytes_of (big_endian 4 (Int.unsigned word2)) ++ bytes_of (big_endian 4 (Int.unsigned word3))).
  { rewrite pack_address_bytes by lia. subst front index_bytes. rewrite <- !app_assoc. reflexivity. }
  rewrite all_bytes, (bytes_at_app _ (front ++ _)), !(bytes_at_app _ (bytes_of _)), typed_length, !big_endian_length.
  rewrite !offset_offset_val. unfold prefix_at.
  entailer!.
Qed.

(* ---- The four kinds of address of the stateful path ---- *)

Lemma body_address_write_wots_c_public_key : semax_body Vprog Gprog f_shrincs_address_write_wots_c_public_key
  address_write_wots_c_public_key_spec.
Proof.
  start_function.
  forward_call (address, prefix, address_share, prefix_share, height, index, 17, Int.repr 0, Int.repr 0, Int.repr 0).
  entailer!. apply derives_refl.
Qed.

Lemma body_address_write_wots_c_grind : semax_body Vprog Gprog f_shrincs_address_write_wots_c_grind
  address_write_wots_c_grind_spec.
Proof.
  start_function.
  forward_call (address, prefix, address_share, prefix_share, height, index, 22, Int.repr 0, Int.repr 0, Int.repr 0).
  entailer!. apply derives_refl.
Qed.

Lemma body_address_write_fxmss_tree : semax_body Vprog Gprog f_shrincs_address_write_fxmss_tree
  address_write_fxmss_tree_spec.
Proof.
  start_function.
  forward_call (address, prefix, address_share, prefix_share, height, index, 18, Int.repr 0, Int.repr 0, Int.repr 0).
  entailer!. apply derives_refl.
Qed.

Lemma body_address_write_wots_c_hash : semax_body Vprog Gprog f_shrincs_address_write_wots_c_hash
  address_write_wots_c_hash_spec.
Proof.
  start_function.
  forward_call (address, prefix, address_share, prefix_share, height, index, 16, Int.repr 0, chain_index, Int.repr 0).
  entailer!. apply derives_refl.
Qed.
