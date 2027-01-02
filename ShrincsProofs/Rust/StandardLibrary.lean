/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

The functions of the standard library that the crate calls in the builds whose engine is on the instructions of a
processor, and that the library of Aeneas does not have. Each definition says what the documentation of Rust says.
-/
import Aeneas

open Aeneas Aeneas.Std Result ControlFlow Error

/-- `std::array::from_ref`: one value, seen as an array of one. -/
@[rust_fun "core::array::from_ref"]
def core.array.from_ref {T : Type _} (value : T) : Result (Array T 1#usize) := ok (Array.make 1#usize [value])

/-- `std::array::from_mut`: the same, and what is written in the array is written in the value. -/
@[rust_fun "core::array::from_mut"]
def core.array.from_mut {T : Type _} (value : T) : Result ((Array T 1#usize) × (Array T 1#usize → T)) :=
  ok (Array.make 1#usize [value], fun written => written.val[0]'(by simp))

/-- `std::slice::from_ref`: one value, seen as a slice of one. -/
@[rust_fun "core::slice::raw::from_ref"]
def core.slice.raw.from_ref {T : Type _} (value : T) : Result (Slice T) := ok (.from [value] (by scalar_tac))

/-- `std::slice::from_mut`: the same, and what is written in the slice is written in the value. -/
@[rust_fun "core::slice::raw::from_mut"]
def core.slice.raw.from_mut {T : Type _} (value : T) : Result ((Slice T) × (Slice T → T)) :=
  ok (.from [value] (by scalar_tac), fun written => written.val.headD value)

/-- The items from `N * position` on, `N` of them. -/
def chunkAt {T : Type _} (N : Std.Usize) (items : List T) (position : Fin (items.length / N.val)) : Array T N :=
  .from ((items.drop (N.val * position.val)).take N.val) (by
    have inside : N.val * (position.val + 1) ≤ items.length :=
      Nat.le_trans (Nat.mul_le_mul_left _ position.isLt) (Nat.mul_div_le _ _)
    rw [Nat.mul_add, Nat.mul_one] at inside
    rw [List.length_take, List.length_drop]; omega)

/-- As many whole chunks as the items give. -/
def wholeChunks {T : Type _} (N : Std.Usize) (items : Slice T) : Slice (Array T N) :=
  .from (List.ofFn (chunkAt N items.val)) (by
    rw [List.length_ofFn]; exact Nat.le_trans (Nat.div_le_self _ _) items.property)

/-- The items after the last whole chunk. -/
def afterChunks {T : Type _} (N : Std.Usize) (items : Slice T) : Slice T :=
  .from (items.val.drop (N.val * (items.val.length / N.val))) (by
    rw [List.length_drop]; exact Nat.le_trans (Nat.sub_le _ _) items.property)

/-- `as_chunks`: the whole chunks of `N` items, in order, then what is left over. The compiler refuses `N = 0`. -/
@[rust_fun "core::slice::{[@T]}::as_chunks"]
def core.slice.Slice.as_chunks {T : Type _} (N : Std.Usize) (items : Slice T) :
    Result ((Slice (Array T N)) × (Slice T)) :=
  if N.val = 0 then fail .panic else ok (wholeChunks N items, afterChunks N items)

/-- `as_chunks_mut`: the same, and what is written in the chunks and after them is written in the slice, at the same
place. A borrow keeps its length: nothing else can be given back. -/
@[rust_fun "core::slice::{[@T]}::as_chunks_mut"]
def core.slice.Slice.as_chunks_mut {T : Type _} (N : Std.Usize) (items : Slice T) :
    Result (((Slice (Array T N)) × (Slice T)) × (((Slice (Array T N)) × (Slice T)) → Slice T)) :=
  let giveBack (written : (Slice (Array T N)) × (Slice T)) : Slice T :=
    let all := written.1.val.flatMap (fun chunk => chunk.val) ++ written.2.val
    if same_length : all.length = items.val.length then .from all (by rw [same_length]; exact items.property) else items
  if N.val = 0 then fail .panic else ok ((wholeChunks N items, afterChunks N items), giveBack)
