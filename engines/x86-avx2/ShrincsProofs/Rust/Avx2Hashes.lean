/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

What a group of eight hashes gives, in bytes: `F` or `PRF` of one value, or `H` of two, each under an address of its
own. Functions of `src/avx2_hashes.rs`, as Aeneas translated them.
-/
import ShrincsProofs.Rust.Avx2Tails
import ShrincsProofs.Rust.Tails

open Aeneas Aeneas.Std Result
open ShrincsProofs.Spec.Sha256 ShrincsProofs.Spec.Instructions ShrincsProofs.Rust.RoundsByNumber
  ShrincsProofs.Rust.Bytes
open ShrincsProofs.Rust.Avx2Vectors ShrincsProofs.Rust.Avx2Rounds ShrincsProofs.Rust.Avx2Groups
  ShrincsProofs.Rust.Avx2Values
open ShrincsProofs.Rust.Avx2Tails ShrincsProofs.Rust.TweakableHashes ShrincsProofs.Rust.Tails

namespace ShrincsProofs.Rust.Avx2Hashes

open bitcoin2050_shrincs

/-- The bytes of one half of a word. -/
abbrev halfWordBytes (half : BitVec 16) : List Nat := bigEndian 2 half.toNat

/-- The group is ready for every block that begins with these five words, place by place. -/
def ReadyFor (start : HashWords) (heads : Nat → List Word) (group : avx2_hashes.Group) : Prop :=
  ∀ block : Nat → List Word, (∀ place, place < 8 → ∀ t, t < 5 → wordAt (block place) t = (heads place).getD t 0) →
    GroupOf (fun _ => start) block group

theorem group_is_ready (start : HashWords) (from_ : avx2_hashes.Start) (head : Array Avx2.Register 5#usize)
    (heads : Nat → List Word) (start_is : ∀ place, place < 8 → stateAt from_.state place = start)
    (head_is : ∀ t, t < 5 → Each (registerAt head t) fun place => (heads place).getD t 0) :
    avx2_hashes.Group.new from_ head ⦃ group => ReadyFor start heads group ⦄ := by
  refine WP.spec_mono (group_new_spec (fun _ => start) from_ head start_is) ?_
  intro group ready block heads_are
  refine ready block fun t low place small => ?_
  exact (head_is t low place small).trans (heads_are place small t low).symm


theorem value_bytes (registers : Array Avx2.Register 4#usize) (place : Nat) :
    valueAt registers place = (List.range 4).flatMap fun word =>
      halfWordBytes (highHalf (Avx2.dword (registerAt registers word) place))
        ++ halfWordBytes (lowHalf (Avx2.dword (registerAt registers word) place)) := by
  obtain ⟨r0, r1, r2, r3, rfl⟩ := Chunks.four_elements registers
  simp only [valueAt, wordsAt, Array.make_val, List.map_cons, List.map_nil, wordBytes, List.flatMap_cons,
    List.flatMap_nil,
    bytes_of_halves, registerAt, List.range, List.range.loop, List.getD_cons_zero, List.getD_cons_succ]

/-- The words of the block: the five of the head, then the eleven of the tail. -/
def blockOf {count : Std.Usize} (heads : Nat → List Word) (index : Avx2.Register)
    (values : Array (Array Avx2.Register 4#usize) count) (place : Nat) : List Word :=
  heads place ++ (List.range 11).map fun word => tailWord index values word place

theorem hash_of_block {count : Std.Usize} (start : HashWords) (heads : Nat → List Word)
    (five : ∀ place, (heads place).length = 5) (group : avx2_hashes.Group) (ready : ReadyFor start heads group)
    (index : Avx2.Register) (values : Array (Array Avx2.Register 4#usize) count) (few : count.val ≤ 2)
    (tail : Nat → List Nat)
    (bytes_are : ∀ place, place < 8 → wordBytes (blockOf heads index values place) = paddedTail (tail place)) :
    avx2_hashes.Group.hash group index values ⦃ outputs => ∀ place, place < 8 →
      valueAt outputs place = tailHash start (tail place) ⦄ := by
  have sixteen (place : Nat) : (blockOf heads index values place).length = 16 := by simp [blockOf, five]
  refine WP.spec_mono (group_hash_spec group index values few (fun _ => start) (blockOf heads index values) sixteen
    (ready _ fun place _ t low => ?_) fun place _ word low => ?_) ?_
  · rw [wordAt_first _ _ (by rw [sixteen]; omega), blockOf, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by rw [five]; exact low), ← List.getD_eq_getElem?_getD]
  · rw [wordAt_first _ _ (by rw [sixteen]; omega), blockOf, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by rw [five]; omega), five]
    simp [low]
  · intro outputs are place small
    rw [are place small, tailHash, ← bytes_are place small, words_of_wordBytes _ (sixteen place)]

/-- `F` or `PRF` of eight values. -/
theorem hash_of_one (start : HashWords) (heads : Nat → List Word) (five : ∀ place, (heads place).length = 5)
    (group : avx2_hashes.Group) (ready : ReadyFor start heads group) (index : Avx2.Register)
    (values : Array Avx2.Register 4#usize) (address : Nat → List Nat)
    (address_is : ∀ place, place < 8 →
      address place = wordBytes (heads place) ++ halfWordBytes (highHalf (Avx2.dword index place))) :
    avx2_hashes.Group.hash group index (Array.make 1#usize [values]) ⦃ outputs => ∀ place, place < 8 →
      valueAt outputs place = tailHash start (address place ++ valueAt values place) ⦄ := by
  refine hash_of_block start heads five group ready index _ (by simp) _ fun place small => ?_
  have head_length : (wordBytes (heads place)).length = 20 := by
    have all := five place
    match heads place, all with
    | [_, _, _, _, _], _ => simp [wordBytes, Spec.Sha256.bigEndian_length]
  have length : (address place ++ valueAt values place).length = 38 := by
    rw [address_is place small, value_bytes]
    simp [head_length, Spec.Sha256.bigEndian_length, List.range, List.range.loop]
  rw [paddedTail, length, bigEndian_eight _ (by omega), address_is place small, value_bytes, blockOf, wordBytes_append]
  simp only [List.range, List.range.loop, List.map_cons, List.map_nil, tailWord, bitsBefore, valueWord, wordBytes,
    List.flatMap_cons, List.flatMap_nil, Array.make_val, List.append_assoc]
  simp [bytes_of_joined, bigEndian_four, bigEndian_two]

/-- `H` of eight pairs. -/
theorem hash_of_two (start : HashWords) (heads : Nat → List Word) (five : ∀ place, (heads place).length = 5)
    (group : avx2_hashes.Group) (ready : ReadyFor start heads group) (index : Avx2.Register)
    (lefts rights : Array Avx2.Register 4#usize) (address : Nat → List Nat)
    (address_is : ∀ place, place < 8 →
      address place = wordBytes (heads place) ++ halfWordBytes (highHalf (Avx2.dword index place))) :
    avx2_hashes.Group.hash group index (Array.make 2#usize [lefts, rights]) ⦃ outputs => ∀ place, place < 8 →
      valueAt outputs place = tailHash start (address place ++ (valueAt lefts place ++ valueAt rights place)) ⦄ := by
  refine hash_of_block start heads five group ready index _ (by simp) _ fun place small => ?_
  have head_length : (wordBytes (heads place)).length = 20 := by
    have all := five place
    match heads place, all with
    | [_, _, _, _, _], _ => simp [wordBytes, Spec.Sha256.bigEndian_length]
  have length : (address place ++ (valueAt lefts place ++ valueAt rights place)).length = 54 := by
    rw [address_is place small, value_bytes, value_bytes]
    simp [head_length, Spec.Sha256.bigEndian_length, List.range, List.range.loop]
  rw [paddedTail, length, bigEndian_eight _ (by omega), address_is place small, value_bytes, value_bytes, blockOf,
    wordBytes_append]
  simp only [List.range, List.range.loop, List.map_cons, List.map_nil, tailWord, bitsBefore, valueWord, wordBytes,
    List.flatMap_cons, List.flatMap_nil, Array.make_val, List.append_assoc]
  simp [bytes_of_joined, bigEndian_four, bigEndian_two]

end ShrincsProofs.Rust.Avx2Hashes
