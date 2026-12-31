(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The addresses of BIP 363 ("ADRS"), written in Rocq line for line as in Lean
   (ShrincsProofs/Spec/Addresses.lean): 22 bytes, a height or a layer on one byte, an index on eight, the type
   on one, then three words of four bytes. *)

From Stdlib Require Import List ZArith.
From ShrincsProofsC Require Import SpecificationSha256.
Import ListNotations.
Local Open Scope Z_scope.

(* Address.pack of the BIP. *)
Definition pack_address (height index address_type word1 word2 word3 : Z) : list nat :=
  big_endian 1 height ++ big_endian 8 index ++ big_endian 1 address_type
    ++ big_endian 4 word1 ++ big_endian 4 word2 ++ big_endian 4 word3.

(* ---- The types of the stateless path: `layer` and `tree_address` are those of an XMSS tree. ---- *)

(* WotsTwHash, SL_WOTS_TW_HASH. *)
Definition wots_tw_hash_address (layer tree_address keypair_index chain_index hash_index : Z) : list nat :=
  pack_address layer tree_address 0 keypair_index chain_index hash_index.

(* WotsTwPk, SL_WOTS_TW_PK. *)
Definition wots_tw_public_key_address (layer tree_address keypair_index : Z) : list nat :=
  pack_address layer tree_address 1 keypair_index 0 0.

(* XmssTree, SL_XMSS_TREE. *)
Definition xmss_tree_address (layer tree_address tree_height tree_index : Z) : list nat :=
  pack_address layer tree_address 2 0 tree_height tree_index.

(* ForsTree, SL_FORS_TREE. *)
Definition fors_tree_address (layer tree_address keypair_index tree_height tree_index : Z) : list nat :=
  pack_address layer tree_address 3 keypair_index tree_height tree_index.

(* ForsRoots, SL_FORS_ROOTS. *)
Definition fors_roots_address (layer tree_address keypair_index : Z) : list nat :=
  pack_address layer tree_address 4 keypair_index 0 0.

(* ---- The types of the stateful path: `height` and `index` are those of a node of the FXMSS tree. ---- *)

(* WotsCHash, SF_WOTS_C_HASH. *)
Definition wots_c_hash_address (height index chain_index hash_index : Z) : list nat :=
  pack_address height index 16 0 chain_index hash_index.

(* WotsCPk, SF_WOTS_C_PK. *)
Definition wots_c_public_key_address (height index : Z) : list nat := pack_address height index 17 0 0 0.

(* FxmssTree, SF_FXMSS_TREE. *)
Definition fxmss_tree_address (height index : Z) : list nat := pack_address height index 18 0 0 0.

(* WotsCGrind, SF_WOTS_C_GRIND. *)
Definition wots_c_grind_address (height index : Z) : list nat := pack_address height index 22 0 0 0.
