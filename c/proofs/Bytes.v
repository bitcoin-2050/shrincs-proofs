(* Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org *)

(* The bytes of the memory, as the specifications read them: natural numbers. *)

From compcert Require Import Integers.
From Stdlib Require Import List ZArith.

Definition byte_values (bytes : list byte) : list nat :=
  map (fun element => Z.to_nat (Byte.unsigned element)) bytes.
