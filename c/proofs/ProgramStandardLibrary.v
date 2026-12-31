(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* What the proofs take from the C standard library: the promises of memcpy, memset and memcmp (C99, section
   7.21), on bytes. They are believed: the code of these functions is not in the library. *)

Require Import VST.floyd.proofauto.
From ShrincsC Require Import library.
From ShrincsProofsC Require Export ProgramLibrary Memory.
Local Open Scope Z_scope.

Definition memcpy_spec : ident * funspec :=
  DECLARE _memcpy
  WITH destination : val, source : val, destination_share : share, source_share : share, bytes : list byte
  PRE [ tptr tvoid, tptr tvoid, tulong ]
    PROP (writable_share destination_share; readable_share source_share; Zlength bytes <= Int64.max_unsigned)
    PARAMS (destination; source; Vlong (Int64.repr (Zlength bytes)))
    SEP (data_at_ destination_share (tarray tuchar (Zlength bytes)) destination;
         bytes_at source_share bytes source)
  POST [ tptr tvoid ]
    PROP ()
    RETURN (destination)
    SEP (bytes_at destination_share bytes destination; bytes_at source_share bytes source).

Definition memset_spec : ident * funspec :=
  DECLARE _memset
  WITH destination : val, destination_share : share, fill_byte : byte, count : Z
  PRE [ tptr tvoid, tint, tulong ]
    PROP (writable_share destination_share; 0 <= count <= Int64.max_unsigned)
    PARAMS (destination; Vint (Int.repr (Byte.unsigned fill_byte)); Vlong (Int64.repr count))
    SEP (data_at_ destination_share (tarray tuchar count) destination)
  POST [ tptr tvoid ]
    PROP ()
    RETURN (destination)
    SEP (bytes_at destination_share (Zrepeat fill_byte count) destination).

(* The sign of an answer that is not zero is not used here: nothing is said of it. *)
Definition memcmp_spec : ident * funspec :=
  DECLARE _memcmp
  WITH first_pointer : val, second_pointer : val, first_share : share, second_share : share,
       first : list byte, second : list byte
  PRE [ tptr tvoid, tptr tvoid, tulong ]
    PROP (readable_share first_share; readable_share second_share; Zlength first = Zlength second;
          Zlength first <= Int64.max_unsigned)
    PARAMS (first_pointer; second_pointer; Vlong (Int64.repr (Zlength first)))
    SEP (bytes_at first_share first first_pointer; bytes_at second_share second second_pointer)
  POST [ tint ]
    EX answer : int,
    PROP (answer = Int.zero <-> first = second)
    RETURN (Vint answer)
    SEP (bytes_at first_share first first_pointer; bytes_at second_share second second_pointer).

(* Functions counted on, not proved. *)
Definition standard_library : funspecs := [memcpy_spec; memset_spec; memcmp_spec].
