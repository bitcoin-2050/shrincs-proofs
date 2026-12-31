(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The hashes of BIP 363 a verification computes ("Tweakable Hash Functions", "Message Digest
   Functions"), written in Rocq line for line as in Lean (ShrincsProofs/Spec/Hashes.lean). *)

From Stdlib Require Import List ZArith.
From ShrincsProofsC Require Import SpecificationSha256.
Import ListNotations.

(* zeros(count). *)
Definition zeros (count : nat) : list nat := repeat 0%nat count.

(* What T_sl, T_sf, T_k, F and H all are: sha256(pk_seed + zeros(48) + ADRS + input)[:16]. *)
Definition tweakable_hash (pk_seed address input : list nat) : list nat :=
  firstn 16 (sha256 (pk_seed ++ zeros 48 ++ address ++ input)).

(* H_grind: of the address, the first 10 bytes only. *)
Definition grind_hash (pk_seed address digest : list nat) (counter : Z) : list nat :=
  firstn 16 (sha256 (pk_seed ++ zeros 48 ++ firstn 10 address ++ digest ++ zeros 8 ++ big_endian 2 counter)).

(* H_msg_sf. *)
Definition stateful_message_digest (randomizer pk_seed sf_root : list nat) (leaf_height leaf_index : Z)
    (message : list nat) : list nat :=
  let leaf := big_endian 1 leaf_height ++ big_endian 8 leaf_index in
  sha256 (randomizer ++ pk_seed ++ sha256 (randomizer ++ pk_seed ++ sf_root ++ leaf ++ message) ++ leaf).

(* H_msg_sl. *)
Definition stateless_message_digest (randomizer pk_seed sl_root message : list nat) : list nat :=
  sha256 (randomizer ++ pk_seed ++ sha256 (randomizer ++ pk_seed ++ sl_root ++ message) ++ zeros 4).
