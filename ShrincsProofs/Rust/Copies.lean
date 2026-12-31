/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

Ranges of bytes, as the translated Rust reads and writes them: reading a range of a slice, writing a slice
over a range of an array, and the big-endian bytes of a number.
-/
import ShrincsProofs.Spec.Sha256Lemmas
import ShrincsProofs.Rust.Extracted.Crate

open Aeneas Aeneas.Std Result
open ShrincsProofs.Spec.Sha256

namespace ShrincsProofs.Rust.Copies

/-- The values of a list of bytes. -/
def byteValues (bytes : List Std.U8) : List Nat := bytes.map (·.val)

theorem byteValues_length (bytes : List Std.U8) : (byteValues bytes).length = bytes.length := by
  simp [byteValues]

/-- `&data[start..stop]`. -/
theorem read_range (data : Slice Std.U8) (start stop : Std.Usize) (ordered : start.val ≤ stop.val)
    (inside : stop.val ≤ data.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) data
      { start := start, «end» := stop } ⦃ range =>
        range.length = stop.val - start.val ∧
        byteValues range.val = ((byteValues data.val).drop start.val).take (stop.val - start.val) ⦄ := by
  have bounds : start ≤ stop ∧ stop.val ≤ data.length := ⟨by scalar_tac, inside⟩
  have length : data.val.length = data.length := rfl
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index, bounds,
    and_self, ↓reduceIte, WP.spec_ok, Slice.length, Slice.from_val, List.slice, byteValues,
    List.length_take, List.length_drop, List.map_take, List.map_drop]
  refine ⟨by omega, trivial⟩

/-- `&values[..stop]`. -/
theorem read_prefix {length : Std.Usize} (values : Array Std.U8 length) (stop : Std.Usize)
    (inside : stop.val ≤ length.val) :
    core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8))
      values { «end» := stop } ⦃ range => byteValues range.val = (byteValues values.val).take stop.val ⦄ := by
  have values_length : values.val.length = length.val := by simp
  have bound : stop.val ≤ (Array.to_slice values).length := by
    simp only [Array.to_slice, Slice.length, Slice.from_val]; omega
  simp only [core.array.Array.index, core.slice.index.Slice.index, core.ops.index.IndexSlice,
    core.slice.index.SliceIndexRangeToUsizeSlice.index]
  split
  · simp only [WP.spec_ok, Slice.from_val, List.slice, Array.to_slice, byteValues, List.map_take, List.drop_zero,
      Nat.sub_zero]
  · scalar_tac

/-- `values[start..stop].copy_from_slice(source)`: the slice lent, and what the array becomes. -/
theorem write_range {length : Std.Usize} (values : Array Std.U8 length) (start stop : Std.Usize)
    (ordered : start.val ≤ stop.val) (inside : stop.val ≤ length.val) :
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) values { start := start, «end» := stop }
      ⦃ lent => lent.1.length = stop.val - start.val ∧
        ∀ source : Slice Std.U8, source.length = stop.val - start.val →
          byteValues (lent.2 source).val = (byteValues values.val).take start.val ++ byteValues source.val
            ++ (byteValues values.val).drop stop.val ⦄ := by
  have values_length : values.val.length = length.val := by simp
  have bounds : start ≤ stop ∧ stop.val ≤ (Array.to_slice values).length := by
    refine ⟨by scalar_tac, ?_⟩
    simp only [Array.to_slice, Slice.length, Slice.from_val]; omega
  simp only [core.array.Array.index_mut, core.slice.index.Slice.index_mut, core.ops.index.IndexMutSlice,
    core.slice.index.SliceIndexRangeUsizeSlice.index_mut, bounds, and_self, ↓reduceIte, bind_tc_ok, WP.spec_ok]
  constructor
  · simp only [Slice.length, Slice.from_val, List.slice, Array.to_slice, List.length_take, List.length_drop]
    omega
  · intro source source_length
    have all : min source.val.length (values.val.length - start.val) = source.val.length := by
      have : source.val.length = source.length := rfl
      omega
    have after : start.val + source.val.length = stop.val := by
      have : source.val.length = source.length := rfl
      omega
    rw [Array.from_slice_val]
    · simp only [Slice.from_val, Array.to_slice, List.setSlice!, all, List.take_length, after, byteValues,
        List.map_append, List.map_take, List.map_drop]
    · simp [Array.to_slice, values_length]

/-- The copy itself: the source, when the lengths agree. -/
theorem copy_same_length (destination source : Slice Std.U8) (same : destination.length = source.length) :
    core.slice.Slice.copy_from_slice core.marker.CopyU8 destination source = ok source := by
  have lengths : destination.len = source.len := by
    apply UScalar.eq_of_val_eq
    simpa [Slice.len_val] using same
  simp [core.slice.Slice.copy_from_slice, lengths]

theorem bytes_of_16_bits (value : BitVec 16) : value.toBEBytes.map BitVec.toNat = bigEndian 2 value.toNat := by
  simp [bigEndian, BitVec.toBEBytes, BitVec.toLEBytes, List.range, List.range.loop,
    Nat.shiftRight_eq_div_pow]

theorem bytes_of_32_bits (value : BitVec 32) : value.toBEBytes.map BitVec.toNat = bigEndian 4 value.toNat := by
  have small : value.toNat < 2 ^ 32 := value.isLt
  simp [bigEndian, BitVec.toBEBytes, BitVec.toLEBytes, List.range, List.range.loop,
    Nat.shiftRight_eq_div_pow]
  omega

theorem bytes_of_64_bits (value : BitVec 64) : value.toBEBytes.map BitVec.toNat = bigEndian 8 value.toNat := by
  have small : value.toNat < 2 ^ 64 := value.isLt
  simp [bigEndian, BitVec.toBEBytes, BitVec.toLEBytes, List.range, List.range.loop,
    Nat.shiftRight_eq_div_pow]
  omega

theorem u16_bytes (value : Std.U16) :
    byteValues (core.num.U16.to_be_bytes value).val = bigEndian 2 value.val := by
  rw [show value.val = value.bv.toNat from rfl, ← bytes_of_16_bits value.bv]
  simp only [core.num.U16.to_be_bytes, Array.from_val, byteValues, List.map_map]
  rfl

theorem u32_bytes (value : Std.U32) :
    byteValues (core.num.U32.to_be_bytes value).val = bigEndian 4 value.val := by
  rw [show value.val = value.bv.toNat from rfl, ← bytes_of_32_bits value.bv]
  simp only [core.num.U32.to_be_bytes, Array.from_val, byteValues, List.map_map]
  rfl

theorem u64_bytes (value : Std.U64) :
    byteValues (core.num.U64.to_be_bytes value).val = bigEndian 8 value.val := by
  rw [show value.val = value.bv.toNat from rfl, ← bytes_of_64_bits value.bv]
  simp only [core.num.U64.to_be_bytes, Array.from_val, byteValues, List.map_map]
  rfl

/-- A computation that keeps a promise gives a value, and this value keeps it: the proofs then go on with an
equality, whatever the shape of what follows. -/
theorem value_of_spec {α : Type} {computation : Result α} {promise : α → Prop}
    (kept : WP.spec computation promise) : ∃ value, computation = ok value ∧ promise value := by
  cases computation using Result.cases with
  | ret value => exact ⟨value, rfl, (WP.spec_ok value).mp kept⟩
  | vis effect continuation => exact absurd kept (by simp)
  | div => exact absurd kept (by simp)

end ShrincsProofs.Rust.Copies
