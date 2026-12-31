(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The program the proofs of src/indexes.h speak of, as clightgen (CompCert, INRIA) read it, and the
   promise of each of its functions. The logic is the one of VST. *)

Require Import VST.floyd.proofauto.
From ShrincsC Require Import library.
From ShrincsProofsC Require Export ProgramLibrary.
From ShrincsProofsC Require Import SpecificationBase2b SpecificationIndexes.
Local Open Scope Z_scope.

(* Values as the words of the memory: 16-bit for base_2b, bytes for the chain indexes. *)
Definition stored (values : list nat) : list val :=
  map (fun value => Vint (Int.repr (Z.of_nat value))) values.

Definition base_2b_spec : ident * funspec :=
  DECLARE _shrincs_base_2b
  WITH values_pointer : val, bytes_pointer : val, values_share : share, bytes_share : share,
       count : Z, bytes : list byte, bits : Z
  PRE [ tptr tushort, tulong, tptr tuchar, tulong, tuint ]
    PROP (writable_share values_share; readable_share bytes_share; 1 <= bits <= 16;
          0 <= count; 2 * count + 2 <= Int64.max_unsigned; Zlength bytes <= Int64.max_unsigned)
    PARAMS (values_pointer; Vlong (Int64.repr count); bytes_pointer;
            Vlong (Int64.repr (Zlength bytes)); Vint (Int.repr bits))
    SEP (data_at_ values_share (tarray tushort count) values_pointer;
         data_at bytes_share (tarray tuchar (Zlength bytes)) (map Vubyte bytes) bytes_pointer)
  POST [ tvoid ]
    PROP ()
    RETURN ()
    SEP (data_at values_share (tarray tushort count)
           (stored (base2b (byte_values bytes) (Z.to_nat bits) (Z.to_nat count))) values_pointer;
         data_at bytes_share (tarray tuchar (Zlength bytes)) (map Vubyte bytes) bytes_pointer).


Definition wots_tw_message_to_indexes_spec : ident * funspec :=
  DECLARE _shrincs_wots_tw_message_to_indexes
  WITH indexes_pointer : val, message_pointer : val, indexes_share : share, message_share : share,
       message : list byte
  PRE [ tptr tuchar, tptr tuchar ]
    PROP (writable_share indexes_share; readable_share message_share; Zlength message = 16)
    PARAMS (indexes_pointer; message_pointer)
    SEP (data_at_ indexes_share (tarray tuchar 35) indexes_pointer;
         data_at message_share (tarray tuchar 16) (map Vubyte message) message_pointer)
  POST [ tvoid ]
    PROP ()
    RETURN ()
    SEP (data_at indexes_share (tarray tuchar 35)
           (stored (wots_tw_message_to_indexes (byte_values message))) indexes_pointer;
         data_at message_share (tarray tuchar 16) (map Vubyte message) message_pointer).

Definition wots_c_constant_sum_indexes_spec : ident * funspec :=
  DECLARE _shrincs_wots_c_constant_sum_indexes
  WITH indexes_pointer : val, hash_pointer : val, indexes_share : share, hash_share : share,
       grind_hash : list byte
  PRE [ tptr tuchar, tptr tuchar ]
    PROP (writable_share indexes_share; readable_share hash_share; Zlength grind_hash = 16)
    PARAMS (indexes_pointer; hash_pointer)
    SEP (data_at_ indexes_share (tarray tuchar 32) indexes_pointer;
         data_at hash_share (tarray tuchar 16) (map Vubyte grind_hash) hash_pointer)
  POST [ tint ]
    PROP ()
    RETURN (Vint (if constant_sum_found (byte_values grind_hash) then Int.one else Int.zero))
    SEP (data_at indexes_share (tarray tuchar 32)
           (stored (base2b (byte_values grind_hash) chain_bits wots_c_chains)) indexes_pointer;
         data_at hash_share (tarray tuchar 16) (map Vubyte grind_hash) hash_pointer).

Definition Gprog : funspecs :=
  [base_2b_spec; wots_tw_message_to_indexes_spec; wots_c_constant_sum_indexes_spec].

(* The functions proved, in the same order. *)
Definition proved_functions : list (ident * Clight.fundef) :=
  [(_shrincs_base_2b, Internal f_shrincs_base_2b);
   (_shrincs_wots_tw_message_to_indexes, Internal f_shrincs_wots_tw_message_to_indexes);
   (_shrincs_wots_c_constant_sum_indexes, Internal f_shrincs_wots_c_constant_sum_indexes)].
