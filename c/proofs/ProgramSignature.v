(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The promises of the decoding of a signature with state (src/signature.h): what the BIP refuses before any hash is
   refused, and the rest is cut where the BIP cuts it. *)

Require Import VST.floyd.proofauto.
From ShrincsC Require Import library.
From ShrincsProofsC Require Export ProgramLibrary Memory.
From ShrincsProofsC Require Import SpecificationSha256 SpecificationStateful SpecificationVerify ProgramStandardLibrary
  ProgramTrees.
Local Open Scope Z_scope.

Definition t_error_detail := Tstruct _shrincs_error_detail noattr.
Definition t_stateful_signature := Tstruct _shrincs_stateful_signature noattr.

(* ---- The places of a signature whose leaf is at `height` ---- *)

Definition number_of (bytes : list byte) : Z := from_bytes (byte_values bytes).

(* The first byte, the randomizer and the leaf index. *)
Definition header_size (height : Z) : Z := 17 + leaf_index_size (255 - height).
Definition leaf_index_of (signature : list byte) (height : Z) : Z :=
  number_of (sublist 17 (header_size height) signature).
Definition randomizer_of (signature : list byte) : list byte := sublist 1 17 signature.
Definition counter_of (signature : list byte) (height : Z) : Z :=
  number_of (sublist (header_size height) (header_size height + 2) signature).
Definition chain_values_of (signature : list byte) (height : Z) : list byte :=
  sublist (header_size height + 2) (header_size height + 514) signature.
Definition path_of (signature : list byte) (height : Z) : list byte :=
  sublist (header_size height + 514) (Zlength signature) signature.

(* ---- What the BIP asks before any hash ---- *)

Definition index_fits (height index : Z) : bool := (32 <=? 255 - height) || (index <? 2 ^ (255 - height)).
Definition well_formed (signature : list byte) (height : Z) : bool :=
  (548 <=? Zlength signature) && (Zlength signature <=? 4615) && index_fits height (leaf_index_of signature height)
    && (Zlength signature =? header_size height + 514 + 16 * (255 - height)).

(* The reasons a refusal gives are not part of these promises: something is written in the detail, or nothing. *)
Definition decode_leaf_index_spec : ident * funspec :=
  DECLARE _shrincs_decode_leaf_index
  WITH leaf_index : val, bytes_pointer : val, detail : val, index_share : share, bytes_share : share,
       detail_share : share, index_bytes : list byte, height : Z
  PRE [ tptr tuint, tptr tuchar, tulong, tuint, tptr t_error_detail ]
    PROP (writable_share index_share; readable_share bytes_share; writable_share detail_share;
          Zlength index_bytes <= 4; 0 <= height < 255)
    PARAMS (leaf_index; bytes_pointer; Vlong (Int64.repr (Zlength index_bytes)); Vint (Int.repr (255 - height)); detail)
    SEP (data_at_ index_share tuint leaf_index; bytes_at bytes_share index_bytes bytes_pointer;
         data_at_ detail_share t_error_detail detail)
  POST [ tint ]
    EX status : int,
    PROP (status = Int.zero <-> index_fits height (number_of index_bytes) = true)
    RETURN (Vint status)
    SEP (data_at index_share tuint
           (if index_fits height (number_of index_bytes) then Vint (Int.repr (number_of index_bytes)) else Vundef)
           leaf_index;
         bytes_at bytes_share index_bytes bytes_pointer; data_at_ detail_share t_error_detail detail).

(* The view of a signature: the leaf, the counter, and pointers into the signature. *)
Definition view_of (signature : list byte) (height : Z) (pointer : val) : reptype t_stateful_signature :=
  ((Vint (Int.repr height), Vint (Int.repr (leaf_index_of signature height))),
   (offset_val 1 pointer, (Vint (Int.repr (counter_of signature height)),
     (offset_val (header_size height + 2) pointer, (offset_val (header_size height + 514) pointer,
       Vlong (Int64.repr (255 - height))))))).

Definition decode_stateful_spec : ident * funspec :=
  DECLARE _shrincs_decode_stateful
  WITH view : val, signature_pointer : val, detail : val, view_share : share, signature_share : share,
       detail_share : share, signature : list byte, height : Z
  PRE [ tptr t_stateful_signature, tuchar, tptr tuchar, tulong, tptr t_error_detail ]
    PROP (writable_share view_share; readable_share signature_share; writable_share detail_share; 0 <= height < 255;
          0 < Zlength signature <= Int64.max_unsigned)
    PARAMS (view; Vint (Int.repr height); signature_pointer; Vlong (Int64.repr (Zlength signature)); detail)
    SEP (data_at_ view_share t_stateful_signature view; bytes_at signature_share signature signature_pointer;
         data_at_ detail_share t_error_detail detail)
  POST [ tint ]
    EX status : int,
    PROP (status = Int.zero <-> well_formed signature height = true)
    RETURN (Vint status)
    SEP (if well_formed signature height then
           data_at view_share t_stateful_signature (view_of signature height signature_pointer) view
         else data_at_ view_share t_stateful_signature view;
         bytes_at signature_share signature signature_pointer; data_at_ detail_share t_error_detail detail).

Definition signature_promises : funspecs := [decode_leaf_index_spec; decode_stateful_spec].

(* The functions proved, in the same order. *)
Definition signature_functions : list (ident * Clight.fundef) :=
  [(_shrincs_decode_leaf_index, Internal f_shrincs_decode_leaf_index);
   (_shrincs_decode_stateful, Internal f_shrincs_decode_stateful)].

Definition Gprog : funspecs := signature_promises.
