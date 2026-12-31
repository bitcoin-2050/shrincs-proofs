(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* shrincs_verify of BIP 363 ("SHRINCS Algorithms"), written in Rocq line for line as in Lean
   (ShrincsProofs/Spec/Verify.lean): what a valid signature is. The first byte of the signature says the path; the
   checks come in the order of the BIP. The BIP asks for a message of at most 2 ^ 61 - 384 bytes: this definition says
   nothing of a longer one. *)

From Stdlib Require Import List ZArith Bool.
From ShrincsProofsC Require Import SpecificationSha256 SpecificationHashes SpecificationStateful SpecificationStateless.
Import ListNotations.
Local Open Scope Z_scope.

Definition same_bytes (left right : list nat) : bool :=
  if list_eq_dec Nat.eq_dec left right then true else false.

(* ceildiv(min(leaf_depth, FXMSS_INDEX_BITS), 8): the bytes of a leaf index. *)
Definition leaf_index_size (leaf_depth : Z) : Z := (Z.min leaf_depth 32 + 7) / 8.

(* The length of a list of bytes. *)
Definition size (bytes : list nat) : Z := Z.of_nat (length bytes).

(* The stateful path of shrincs_verify, once the three parts of the public key are known. *)
Definition verify_stateful (message signature context pk_seed sl_root sf_root : list nat) : bool :=
  let leaf_height := Z.of_nat (nth 0 signature 0%nat) in
  let leaf_depth := fxmss_height - leaf_height in
  let index_size := Z.to_nat (leaf_index_size leaf_depth) in
  let leaf_index := from_bytes (slice signature 17 (17 + index_size)) in
  let fxmss_signature := skipn (17 + index_size) signature in
  if (size signature <? 548) || (4615 <? size signature) then
    false
  else if (leaf_depth <? 32) && (2 ^ leaf_depth <=? leaf_index) then
    false
  else if negb (size fxmss_signature =? 514 + leaf_depth * 16) then
    false
  else
    let bound_message := big_endian 1 0 ++ big_endian 1 (size context) ++ context ++ sl_root ++ message in
    let message_digest :=
      stateful_message_digest (slice signature 1 17) pk_seed sf_root leaf_height leaf_index bound_message in
    match fxmss_public_key_from_signature leaf_index leaf_height fxmss_signature message_digest pk_seed with
    | Some root => same_bytes root sf_root
    | None => false
    end.

(* shrincs_verify. *)
Definition shrincs_verify (message signature context public_key : list nat) : bool :=
  if 255 <? size context then
    false
  else if negb (size public_key =? 48) then
    false
  else
    let pk_seed := slice public_key 0 16 in
    let sl_root := slice public_key 16 32 in
    let sf_root := slice public_key 32 48 in
    match signature with
    | [] => false
    | indicator :: rest =>
      if Z.of_nat indicator =? fxmss_height then
        slh_dsa_verify (sf_root ++ message) rest context pk_seed sl_root
      else
        verify_stateful message signature context pk_seed sl_root sf_root
    end.
