/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

Many blocks from one state, on the SHA instructions of x86-64 (`src/sha256_x86_lanes.rs`), as Aeneas translated it: two
blocks at once, an odd last one alone. Each output is the one that the portable engine gives.
-/
import ShrincsProofs.Rust.HashedBlocks
import ShrincsProofs.Rust.X86Lanes

open Aeneas Aeneas.Std Result
open ShrincsProofs.Spec ShrincsProofs.Spec.Sha256 ShrincsProofs.Spec.Instructions
open ShrincsProofs.Rust.Sha256 ShrincsProofs.Rust.Copies ShrincsProofs.Rust.Loops ShrincsProofs.Rust.X86Lanes
open ShrincsProofs.Rust.TweakableHashes ShrincsProofs.Rust.HashedBlocks ShrincsProofs.Rust.Chunks

namespace ShrincsProofs.Rust.X86Hashes

open bitcoin2050_shrincs

theorem store_digests_spec {LANES : Std.Usize} (lanes : Array sha256_x86_lanes.LaneVectors LANES)
    (outputs : Array (Array Std.U8 16#usize) LANES) :
    sha256_x86_lanes.store_digests lanes outputs ⦃ stored => ∀ (place : Nat) (lane : sha256_x86_lanes.LaneVectors),
      lanes.val[place]? = some lane → ∃ output, stored.val[place]? = some output ∧
        outputValues output = (digestBytes (laneHash lane)).take 16 ⦄ := by
  unfold sha256_x86_lanes.store_digests sha256_x86_lanes.store_digests_loop
  apply WP.spec_mono (every_place_of_array
    (fun place _ output => ∀ lane, lanes.val[place]? = some lane →
      outputValues output = (digestBytes (laneHash lane)).take 16) _ _ ?turn ?stop)
  case turn =>
    intro current index before inside current_is _
    have below : index < LANES := by scalar_tac
    obtain ⟨next, next_is, next_value⟩ := next_index index LANES inside
    obtain ⟨lane, lane_there⟩ : ∃ lane, lanes.val[index.val]? = some lane :=
      ⟨_, List.getElem?_eq_getElem (by simpa using inside)⟩
    unfold sha256_x86_lanes.store_digests_loop.body sha256_x86_lanes.truncated_digest
    simp only [below, ↓reduceIte, array_read _ _ _ lane_there, bind_ok]
    apply WP.spec_bind (Pₘ := fun output => outputValues output = (digestBytes (laneHash lane)).take 16)
    · apply WP.spec_bind (store_state_spec lane)
      intro state state_is
      apply WP.spec_mono (truncated_digest_spec state)
      intro output output_is
      rw [outputValues, output_is, state_is]
    · intro output output_is
      simp only [array_write _ _ _ output current_is, next_is, bind_ok, WP.spec_ok]
      refine ⟨_, _, rfl, next_value, fun other other_is => ?_⟩
      rw [lane_there] at other_is
      cases other_is
      exact output_is
  case stop =>
    intro current index past
    have not_below : ¬ index < LANES := by scalar_tac
    unfold sha256_x86_lanes.store_digests_loop.body
    simp only [not_below, ↓reduceIte, WP.spec_ok]
  intro stored stored_are place lane lane_is
  have inside : place < LANES.val := by simpa using (List.getElem?_eq_some_iff.mp lane_is).1
  obtain ⟨output, output_is, output_value⟩ := stored_are place _ (List.getElem?_eq_getElem (by simpa using inside))
  exact ⟨output, output_is, output_value lane lane_is⟩

theorem hash_lanes_spec {LANES : Std.Usize} (start : Array Std.U32 8#usize) (blocks : BlockGroup LANES)
    (outputs : Array (Array Std.U8 16#usize) LANES) :
    sha256_x86_lanes.hash_lanes start blocks outputs ⦃ hashed =>
      List.Forall₂ (HashedFrom (hashWordsOf start)) blocks.val hashed.val ⦄ := by
  obtain ⟨empty, empty_lane⟩ := empty_is
  unfold sha256_x86_lanes.hash_lanes
  apply WP.spec_bind (load_state_spec start)
  rintro ⟨abef, cdgh⟩ start_is
  simp only [uncurry_apply_pair, empty_lane, bind_ok]
  apply WP.spec_bind (load_blocks_spec _ blocks)
  intro loaded loaded_are
  apply WP.spec_bind (compress_loaded_blocks_spec loaded)
  intro compressed compressed_are
  apply WP.spec_mono (store_digests_spec compressed outputs)
  intro hashed hashed_are
  apply related_of_places _ _ _ (by simp)
  intro place block block_is
  have inside : place < LANES.val := by simpa using (List.getElem?_eq_some_iff.mp block_is).1
  obtain ⟨lane, lane_is, lane_hash, lane_words⟩ := loaded_are place _ (by
    rw [Array.repeat_val]; exact List.getElem?_replicate_of_lt inside)
  obtain ⟨after, after_is, after_hash⟩ := place_of_related compressed_are place lane lane_is
  obtain ⟨output, output_is, output_value⟩ := hashed_are place after after_is
  refine ⟨output, output_is, ?_⟩
  have start_lane : X86.hashOf abef cdgh = hashWordsOf start := start_is
  rw [HashedFrom, output_value, after_hash, lane_hash, lane_words block block_is, hashFrom, laneHash, start_lane]

/-- **The engine hashes each block from the state**, into the output at its place. -/
theorem hash_blocks_with_instructions_spec (start : Array Std.U32 8#usize) (blocks : Slice (Array Std.U8 64#usize))
    (outputs : Slice (Array Std.U8 16#usize)) (same_length : outputs.length = blocks.length) :
    sha256_x86_lanes.hash_blocks_with_instructions start blocks outputs ⦃ hashed =>
      FirstHashed (hashWordsOf start) blocks hashed blocks.length ⦄ := by
  have lengths : outputs.val.length = blocks.val.length := same_length
  obtain ⟨giveBack, chunks_are, gives⟩ := as_chunks_mut_gives 2#usize outputs (by simp)
  unfold sha256_x86_lanes.hash_blocks_with_instructions
  simp only [as_chunks_is 2#usize blocks (by simp), chunks_are, bind_ok, uncurry_apply_pair]
  have pairs_count : (Slice.len (wholeChunks 2#usize blocks)).val = (wholeChunks 2#usize outputs).val.length := by
    rw [Slice.len_val, Slice.length, wholeChunks_length, wholeChunks_length, lengths]
  unfold sha256_x86_lanes.hash_blocks_with_instructions_loop
  apply WP.spec_bind (every_place_of_slice (fun place _ after => ∀ pair : Array (Array Std.U8 64#usize) 2#usize,
    (wholeChunks 2#usize blocks).val[place]? = some pair →
      List.Forall₂ (HashedFrom (hashWordsOf start)) pair.val after.val) _ _ ?turn ?stop)
  case turn =>
    intro current index before _ current_is start_is
    have inside : index.val < (Slice.len (wholeChunks 2#usize blocks)).val := by
      rw [pairs_count]; exact (List.getElem?_eq_some_iff.mp start_is).1
    have below : index < Slice.len (wholeChunks 2#usize blocks) := by scalar_tac
    obtain ⟨next, next_is, next_value⟩ := next_index index _ inside
    obtain ⟨pair, pair_there⟩ : ∃ pair, (wholeChunks 2#usize blocks).val[index.val]? = some pair :=
      ⟨_, List.getElem?_eq_getElem (by rw [Slice.len_val] at inside; exact inside)⟩
    unfold sha256_x86_lanes.hash_blocks_with_instructions_loop.body
    simp only [below, ↓reduceIte, slice_read _ _ _ pair_there, slice_read_mut _ _ _ current_is, bind_ok,
      uncurry_apply_pair]
    apply WP.spec_bind (hash_lanes_spec start pair before)
    intro after after_good
    simp only [next_is, bind_ok, WP.spec_ok]
    refine ⟨_, _, rfl, next_value, fun other other_is => ?_⟩
    rw [pair_there] at other_is
    cases other_is
    exact after_good
  case stop =>
    intro current index _ past
    have not_below : ¬ index < Slice.len (wholeChunks 2#usize blocks) := by
      have : (wholeChunks 2#usize outputs).length = (wholeChunks 2#usize outputs).val.length := rfl
      scalar_tac
    unfold sha256_x86_lanes.hash_blocks_with_instructions_loop.body
    simp only [not_below, ↓reduceIte, WP.spec_ok]
  rintro pairs ⟨pairs_length, pairs_are⟩
  have same_count : pairs.val.length = (wholeChunks 2#usize blocks).val.length := by
    have : pairs.val.length = (wholeChunks 2#usize outputs).val.length := pairs_length
    rw [this, wholeChunks_length, wholeChunks_length, lengths]
  have pairs_good := related_of_places
    (fun one two => List.Forall₂ (HashedFrom (hashWordsOf start)) one.val two.val) _ pairs.val same_count
    (fun place pair pair_is => by
      have pair_inside : place < (wholeChunks 2#usize outputs).val.length := by
        rw [wholeChunks_length, lengths, ← wholeChunks_length]
        exact (List.getElem?_eq_some_iff.mp pair_is).1
      obtain ⟨after, after_is, after_good⟩ := pairs_are place _ (List.getElem?_eq_getElem pair_inside)
      exact ⟨after, after_is, after_good pair pair_is⟩)
  have finish (after : Slice (Array Std.U8 16#usize))
      (after_good : List.Forall₂ (HashedFrom (hashWordsOf start)) (afterChunks 2#usize blocks).val after.val) :
      FirstHashed (hashWordsOf start) blocks (giveBack (pairs, after)) blocks.length := by
    have all_good := joined_related _ _ _ _ _ pairs_good after_good
    rw [chunks_join] at all_good
    apply firstHashed_of_related
    rw [gives pairs after (by rw [← all_good.length_eq, lengths])]
    exact all_good
  have after_lengths : (afterChunks 2#usize outputs).val.length = (afterChunks 2#usize blocks).val.length := by
    simp [afterChunks, lengths]
  simp only [core.slice.Slice.is_empty, bind_ok, decide_eq_true_eq]
  split
  · rename_i none
    have empty : (afterChunks 2#usize blocks).val = [] := List.length_eq_zero_iff.mp none
    have empty_outputs : (afterChunks 2#usize outputs).val = [] :=
      List.length_eq_zero_iff.mp (by rw [after_lengths, empty]; rfl)
    simp only [WP.spec_ok]
    exact finish _ (by rw [empty, empty_outputs]; exact List.Forall₂.nil)
  · rename_i some_left
    obtain ⟨last, last_is⟩ := not_empty_is_one blocks some_left
    obtain ⟨last_output, last_output_is⟩ : ∃ output, (afterChunks 2#usize outputs).val = [output] :=
      List.length_eq_one_iff.mp (by rw [after_lengths, last_is]; rfl)
    have there : (afterChunks 2#usize blocks).val[(0#usize).val]? = some last := by rw [last_is]; rfl
    have output_there : (afterChunks 2#usize outputs).val[(0#usize).val]? = some last_output := by
      rw [last_output_is]; rfl
    simp only [slice_read _ _ _ there, slice_read_mut _ _ _ output_there, core.array.from_ref, core.array.from_mut,
      bind_ok, uncurry_apply_pair]
    apply WP.spec_bind (hash_lanes_spec start _ _)
    intro hashed hashed_good
    simp only [WP.spec_ok]
    apply finish
    obtain ⟨output, output_is, is_good⟩ := place_of_related hashed_good 0 last (by rw [Array.make_val]; rfl)
    have written_back := (List.getElem?_eq_some_iff.mp output_is).2
    rw [← written_back] at is_good
    rw [Slice.set_val_eq, last_is, last_output_is]
    exact List.Forall₂.cons is_good List.Forall₂.nil

end ShrincsProofs.Rust.X86Hashes
