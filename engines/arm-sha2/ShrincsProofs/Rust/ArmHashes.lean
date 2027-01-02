/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

Many blocks from one state, on the SHA-2 instructions of 64-bit Arm processors (`src/arm_hashes.rs`,
`src/arm_tweakable.rs`), as Aeneas translated it: four blocks at once, one to three last ones together. Each output is
the one that the portable engine gives.
-/
import ShrincsProofs.Rust.ArmValues
import ShrincsProofs.Rust.HashedBlocks

open Aeneas Aeneas.Std Result
open ShrincsProofs.Spec ShrincsProofs.Spec.Sha256 ShrincsProofs.Spec.Instructions
open ShrincsProofs.Rust.Sha256 ShrincsProofs.Rust.Chunks ShrincsProofs.Rust.Copies ShrincsProofs.Rust.Loops
open ShrincsProofs.Rust.ArmLanes ShrincsProofs.Rust.ArmRounds ShrincsProofs.Rust.ArmValues
open ShrincsProofs.Rust.Bytes ShrincsProofs.Rust.RoundsByNumber ShrincsProofs.Rust.HashedBlocks ShrincsProofs.Rust.TweakableHashes

namespace ShrincsProofs.Rust.ArmHashes

open bitcoin2050_shrincs

/-- The bytes of what the rounds give are the first sixteen of the digest. -/
theorem bytes_of_hashed (start : HashWords) (block : List Word) (output : Arm.Register)
    (hashed : Hashed start block output) : registerBytes output = (digestBytes (compress start block)).take 16 := by
  rw [registerBytes, hashed, wordBytes]
  generalize compress start block = hash
  have cut : digestBytes hash = ([hash.a, hash.b, hash.c, hash.d].flatMap fun word => bigEndian 4 word.toNat)
      ++ [hash.e, hash.f, hash.g, hash.h].flatMap fun word => bigEndian 4 word.toNat := by
    rw [← List.flatMap_append]; rfl
  rw [cut, List.take_left' (by simp [bigEndian_length])]

/-- The state, in the two registers where the rounds want it. -/
theorem start_load_spec (state : Array Std.U32 8#usize) :
    arm_hashes.Start.load state ⦃ start => Arm.hashOf start.abcd start.efgh = hashWordsOf state ⦄ := by
  obtain ⟨a, b, c, d, e, f, g, h, rfl⟩ := eight_words state
  unfold arm_hashes.Start.load
  simp only [lift, bind_ok]
  apply WP.spec_bind (groups_of_four_spec _)
  rintro halves ⟨halves_length, halves_are⟩
  have all : (Array.to_slice (Array.make 8#usize [a, b, c, d, e, f, g, h])).val = [a, b, c, d, e, f, g, h] := by
    simp [Array.to_slice, Array.make_val]
  rw [all] at halves_length halves_are
  have first_is := List.getElem?_eq_getElem (l := halves.val) (i := (0#usize).val) (by rw [halves_length]; simp)
  have second_is := List.getElem?_eq_getElem (l := halves.val) (i := (1#usize).val) (by rw [halves_length]; simp)
  simp only [slice_read _ _ _ first_is, slice_read _ _ _ second_is, bind_ok]
  apply WP.spec_bind (ArmRounds.load_words_spec _)
  intro abcd abcd_is
  apply WP.spec_bind (ArmRounds.load_words_spec _)
  intro efgh efgh_is
  rw [halves_are _ _ first_is] at abcd_is
  rw [halves_are _ _ second_is] at efgh_is
  simp only [Arm.words, List.map_cons, List.map_nil, UScalar.ofNatCore_val_eq, Nat.mul_zero, List.drop_zero, Nat.mul_one,
    List.drop_succ_cons, List.take_succ_cons, List.take_zero, List.cons.injEq, and_true] at abcd_is efgh_is
  obtain ⟨a_is, b_is, c_is, d_is⟩ := abcd_is
  obtain ⟨e_is, f_is, g_is, h_is⟩ := efgh_is
  simp only [WP.spec_ok, hashWordsOf_make, Arm.hashOf, a_is, b_is, c_is, d_is, e_is, f_is, g_is, h_is]

/-! ## A lane before its rounds -/

/-- Four registers that hold a block hold it as the rounds want it. -/
theorem holds_of_block (registers : Array Arm.Register 4#usize) (group : Nat) (inside : group < 4) :
    ∃ register, registers.val[group]? = some register ∧ Holds (registers.val.flatMap Arm.words) group register := by
  obtain ⟨r0, r1, r2, r3, rfl⟩ := four_elements registers
  have length : ((Array.make 4#usize [r0, r1, r2, r3]).val.flatMap Arm.words).length = 16 := by
    simp [Array.make_val, Arm.words]
  have read : ∀ place, place < 4 → wordAt ((Array.make 4#usize [r0, r1, r2, r3]).val.flatMap Arm.words) (4 * group + place)
      = (([r0, r1, r2, r3].flatMap Arm.words).getD (4 * group + place) 0) := fun place small => by
    rw [wordAt_first _ _ (by rw [length]; omega), Array.make_val]
  rw [Array.make_val] at *
  rcases (by omega : group = 0 ∨ group = 1 ∨ group = 2 ∨ group = 3) with rfl | rfl | rfl | rfl
  all_goals
    refine ⟨_, rfl, fun place small => ?_⟩
    rw [read place small]
    rcases (by omega : place = 0 ∨ place = 1 ∨ place = 2 ∨ place = 3) with rfl | rfl | rfl | rfl <;> rfl

/-- A lane that has done nothing yet, with its block. -/
theorem running_from_zero (start : HashWords) (abcd efgh : Arm.Register) (start_is : Arm.hashOf abcd efgh = start)
    (registers : Array Arm.Register 4#usize) :
    Running start (registers.val.flatMap Arm.words) 0 0 { abcd, efgh, words := registers } := by
  refine ⟨start_is, fun group _ small => ?_⟩
  rw [Nat.mod_eq_of_lt (by omega)]
  exact holds_of_block registers group (by omega)

/-! ## Whole blocks -/

/-- **Each lane hashes its block from the state.** -/
theorem hash_whole_blocks_spec {COUNT : Std.Usize} (self : arm_hashes.Start) (start : HashWords)
    (start_is : Arm.hashOf self.abcd self.efgh = start) (blocks : Array (Array Arm.Register 4#usize) COUNT) :
    arm_hashes.Start.hash_whole_blocks self blocks ⦃ outputs => ∀ (place : Nat) (block : Array Arm.Register 4#usize),
      blocks.val[place]? = some block → ∃ output : Arm.Register, outputs.val[place]? = some output ∧ Hashed start (block.val.flatMap Arm.words) output ⦄ := by
  have block_length (block : Array Arm.Register 4#usize) : (block.val.flatMap Arm.words).length = 16 := by
    obtain ⟨r0, r1, r2, r3, rfl⟩ := four_elements block
    simp [Array.make_val, Arm.words]
  unfold arm_hashes.Start.hash_whole_blocks arm_hashes.Start.hash_whole_blocks_loop
  simp only [arm_vectors.zero, core.core_arch.arm_shared.neon.generated.vdupq_n_u32, bind_ok]
  apply WP.spec_bind (every_place_of_array (fun place before lane => ∀ block, blocks.val[place]? = some block →
    lane = { before with words := block }) _ _ ?turn ?stop)
  case turn =>
    intro current index before inside current_is _
    have below : index < COUNT := by scalar_tac
    obtain ⟨next, next_is, next_value⟩ := next_index index COUNT inside
    have block_is := List.getElem?_eq_getElem (l := blocks.val) (i := index.val) (by simpa using inside)
    unfold arm_hashes.Start.hash_whole_blocks_loop.body
    simp only [below, ↓reduceIte, array_read _ _ _ block_is, array_read_mut _ _ _ current_is, bind_ok,
      uncurry_apply_pair, next_is, WP.spec_ok]
    refine ⟨_, _, rfl, next_value, fun block here => ?_⟩
    rw [block_is] at here
    cases here
    rfl
  case stop =>
    intro current index past
    have not_below : ¬ index < COUNT := by scalar_tac
    unfold arm_hashes.Start.hash_whole_blocks_loop.body
    simp only [not_below, ↓reduceIte, WP.spec_ok]
  intro lanes lanes_are
  let words (place : Nat) : List Word := ((blocks.val[place]?).map fun block => block.val.flatMap Arm.words).getD []
  have words_is (place : Nat) (block : Array Arm.Register 4#usize) (there : blocks.val[place]? = some block) :
      words place = block.val.flatMap Arm.words := by simp [words, there]
  have lengths : ∀ place, place < COUNT.val → (words place).length = 16 := fun place inside => by
    rw [words_is place _ (List.getElem?_eq_getElem (by simpa using inside))]
    exact block_length _
  have running : AllRunning (fun _ => start) words (0#usize).val (0#usize).val lanes := by
    intro place lane lane_is
    have inside : place < COUNT.val := by simpa using (List.getElem?_eq_some_iff.mp lane_is).1
    have block_is := List.getElem?_eq_getElem (l := blocks.val) (i := place) (by simpa using inside)
    obtain ⟨other, other_is, made⟩ := lanes_are place _ (by
      rw [Array.repeat_val]; exact List.getElem?_replicate_of_lt inside)
    rw [lane_is] at other_is
    cases other_is
    rw [made _ block_is, words_is _ _ block_is]
    exact running_from_zero start self.abcd self.efgh start_is _
  apply WP.spec_bind (sixteen_extending_rounds_spec lanes 0#usize _ words (by simp) (by simp) lengths running)
  intro lanes1 running1
  apply WP.spec_mono (finish_from_round_16_spec self lanes1 start start_is words lengths (by simpa using running1))
  intro outputs outputs_are place block block_is
  have inside : place < COUNT.val := by simpa using (List.getElem?_eq_some_iff.mp block_is).1
  have output_is := List.getElem?_eq_getElem (l := outputs.val) (i := place) (by simpa using inside)
  exact ⟨_, output_is, by rw [← words_is _ _ block_is]; exact outputs_are _ _ output_is⟩

/-- The four registers of a block of 64 bytes. -/
theorem load_block_spec (block : Array Std.U8 64#usize) :
    arm_tweakable.load_block block ⦃ registers =>
      registers.val.flatMap Arm.words = blockWords (byteValues block.val) ⦄ := by
  have bytes_length : (Array.to_slice block).val = block.val := by simp [Array.to_slice]
  have chunk_count : (wholeChunks 16#usize (Array.to_slice block)).val.length = 4 := by
    rw [wholeChunks_length, bytes_length]; simp
  have read (place : Std.Usize) (inside : place.val < 4) : ∃ quarter : Array Std.U8 16#usize,
      Slice.index_usize (wholeChunks 16#usize (Array.to_slice block)) place = ok quarter ∧
      byteValues quarter.val = ((byteValues block.val).drop (16 * place.val)).take 16 := by
    have quarter_is := List.getElem?_eq_getElem (l := (wholeChunks 16#usize (Array.to_slice block)).val) (i := place.val)
      (by rw [chunk_count]; exact inside)
    refine ⟨_, slice_read _ _ _ quarter_is, ?_⟩
    rw [wholeChunks_get _ _ _ _ quarter_is, bytes_length]
    simp [byteValues, List.map_take, List.map_drop]
  obtain ⟨q0, q0_is, q0_bytes⟩ := read 0#usize (by simp)
  obtain ⟨q1, q1_is, q1_bytes⟩ := read 1#usize (by simp)
  obtain ⟨q2, q2_is, q2_bytes⟩ := read 2#usize (by simp)
  obtain ⟨q3, q3_is, q3_bytes⟩ := read 3#usize (by simp)
  unfold arm_tweakable.load_block arm_vectors.whole_chunks
  simp only [lift, bind_ok, as_chunks_is 16#usize (Array.to_slice block) (by simp), uncurry_apply_pair, q0_is, q1_is, q2_is, q3_is]
  apply WP.spec_bind (load_value_spec q0); intro r0 r0_is
  apply WP.spec_bind (load_value_spec q1); intro r1 r1_is
  apply WP.spec_bind (load_value_spec q2); intro r2 r2_is
  apply WP.spec_bind (load_value_spec q3); intro r3 r3_is
  simp only [WP.spec_ok, Array.make_val]
  rw [← words_of_registers _ rfl]
  congr 1
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, r0_is, r1_is, r2_is, r3_is, q0_bytes, q1_bytes,
    q2_bytes, q3_bytes]
  have length : (byteValues block.val).length = 64 := by rw [byteValues_length]; simp
  generalize byteValues block.val = bytes at length
  have step (from_here : Nat) : bytes.drop from_here
      = (bytes.drop from_here).take 16 ++ bytes.drop (from_here + 16) := by
    conv_lhs => rw [← List.take_append_drop 16 (bytes.drop from_here), List.drop_drop]
  have all := step 0
  rw [step 16, step 32, step 48, List.drop_of_length_le (i := 64) (by omega)] at all
  simpa using all.symm

/-- The registers are stored at the place where the values begin. -/
theorem store_values_spec (loaded : Slice Arm.Register) (values : Slice (Array Std.U8 16#usize))
    (same_length : values.length = loaded.length) :
    arm_tweakable.store_values loaded 0#usize values ⦃ stored => stored.length = values.length ∧
      ∀ (place : Nat) (register : Arm.Register), loaded.val[place]? = some register →
        ∃ value : Array Std.U8 16#usize, stored.val[place]? = some value ∧ byteValues value.val = registerBytes register ⦄ := by
  have loaded_length : loaded.val.length = loaded.length := rfl
  have values_length : values.val.length = values.length := rfl
  have none_taken : Slice.len values - 0#usize = ok (Slice.len values) := by
    obtain ⟨rest, rest_is, rest_value, _⟩ := value_of_spec (Usize.sub_spec (x := Slice.len values) (y := 0#usize) (by simp))
    rw [rest_is]
    exact congrArg ok (UScalar.eq_of_val_eq (by simpa using rest_value))
  have same : Slice.len values = Slice.len loaded := UScalar.eq_of_val_eq (by simpa [Slice.len_val] using same_length)
  have smallest : core.cmp.impls.OrdUsize.min (Slice.len loaded) (Slice.len values) = Slice.len loaded := by
    rw [same]; simp [core.cmp.impls.OrdUsize.min]
  unfold arm_tweakable.store_values arm_tweakable.store_values_loop
  simp only [none_taken, bind_ok, smallest, lift]
  apply WP.spec_mono (every_place_of_slice (fun place _ value => ∀ register, loaded.val[place]? = some register →
    byteValues value.val = registerBytes register) _ _ ?turn ?stop)
  case turn =>
    intro current index before _ current_is start_is
    have inside : index.val < (Slice.len loaded).val := by
      rw [← same, Slice.len_val]; exact (List.getElem?_eq_some_iff.mp start_is).1
    have below : index < Slice.len loaded := by scalar_tac
    obtain ⟨next, next_is, next_value⟩ := next_index index _ inside
    have register_is := List.getElem?_eq_getElem (l := loaded.val) (i := index.val) (by rw [Slice.len_val] at inside; exact inside)
    have place_is : 0#usize + index = ok index := by
      obtain ⟨sum, sum_is, sum_value⟩ := value_of_spec (Usize.add_spec (x := 0#usize) (y := index) (by scalar_tac))
      rw [sum_is]
      exact congrArg ok (UScalar.eq_of_val_eq (by simpa using sum_value))
    unfold arm_tweakable.store_values_loop.body
    simp only [below, ↓reduceIte, slice_read _ _ _ register_is, bind_ok]
    apply WP.spec_bind (store_value_spec _)
    intro value value_is
    simp only [place_is, slice_write _ _ _ _ current_is, next_is, bind_ok, WP.spec_ok]
    refine ⟨_, _, rfl, next_value, fun register here => ?_⟩
    rw [register_is] at here
    cases here
    exact value_is
  case stop =>
    intro current index _ past
    have not_below : ¬ index < Slice.len loaded := by rw [← same]; scalar_tac
    unfold arm_tweakable.store_values_loop.body
    simp only [not_below, ↓reduceIte, WP.spec_ok]
  rintro stored ⟨stored_length, stored_are⟩
  refine ⟨stored_length, fun place register register_is => ?_⟩
  have inside : place < values.val.length := by
    have := (List.getElem?_eq_some_iff.mp register_is).1
    omega
  obtain ⟨value, value_is, good⟩ := stored_are place _ (List.getElem?_eq_getElem inside)
  exact ⟨value, value_is, good register register_is⟩

theorem hash_blocks_spec {COUNT : Std.Usize} (self : arm_hashes.Start) (start : HashWords)
    (start_is : Arm.hashOf self.abcd self.efgh = start) (blocks : Array (Array Std.U8 64#usize) COUNT)
    (outputs : Slice (Array Std.U8 16#usize)) (same_length : outputs.length = COUNT.val) :
    arm_tweakable.hash_blocks self blocks outputs ⦃ hashed =>
      List.Forall₂ (HashedFrom start) blocks.val hashed.val ⦄ := by
  unfold arm_tweakable.hash_blocks arm_tweakable.hash_blocks_loop
  simp only [arm_vectors.zero, core.core_arch.arm_shared.neon.generated.vdupq_n_u32, bind_ok]
  apply WP.spec_bind (every_place_of_array (fun place _ registers => ∀ block, blocks.val[place]? = some block →
    registers.val.flatMap Arm.words = blockWords (byteValues block.val)) _ _ ?turn ?stop)
  case turn =>
    intro current index before inside current_is _
    have below : index < COUNT := by scalar_tac
    obtain ⟨next, next_is, next_value⟩ := next_index index COUNT inside
    have block_is := List.getElem?_eq_getElem (l := blocks.val) (i := index.val) (by simpa using inside)
    unfold arm_tweakable.hash_blocks_loop.body
    simp only [below, ↓reduceIte, array_read _ _ _ block_is, bind_ok]
    apply WP.spec_bind (load_block_spec _)
    intro registers registers_are
    simp only [array_write _ _ _ _ current_is, next_is, bind_ok, WP.spec_ok]
    refine ⟨_, _, rfl, next_value, fun block here => ?_⟩
    rw [block_is] at here
    cases here
    exact registers_are
  case stop =>
    intro current index past
    have not_below : ¬ index < COUNT := by scalar_tac
    unfold arm_tweakable.hash_blocks_loop.body
    simp only [not_below, ↓reduceIte, WP.spec_ok]
  intro words words_are
  apply WP.spec_bind (hash_whole_blocks_spec self start start_is words)
  intro registers registers_are
  simp only [lift, bind_ok]
  have registers_slice : (Array.to_slice registers).val = registers.val := by simp [Array.to_slice]
  apply WP.spec_mono (store_values_spec _ outputs (by rw [same_length, Slice.length, registers_slice]; simp))
  rintro hashed ⟨hashed_length, hashed_are⟩
  rw [registers_slice] at hashed_are
  apply related_of_places
  · have : hashed.val.length = hashed.length := rfl
    rw [this, hashed_length, same_length]; simp
  · intro place block block_is
    have inside : place < COUNT.val := by simpa using (List.getElem?_eq_some_iff.mp block_is).1
    obtain ⟨loaded, loaded_is, loaded_words⟩ := words_are place _ (by
      rw [Array.repeat_val]; exact List.getElem?_replicate_of_lt inside)
    obtain ⟨register, register_is, register_hashed⟩ := registers_are place loaded loaded_is
    obtain ⟨value, value_is, value_bytes⟩ := hashed_are place register register_is
    refine ⟨value, value_is, ?_⟩
    rw [HashedFrom, outputValues, value_bytes, bytes_of_hashed _ _ _ register_hashed, loaded_words block block_is, hashFrom]

theorem hash_last_blocks_spec (self : arm_hashes.Start) (start : HashWords)
    (start_is : Arm.hashOf self.abcd self.efgh = start) (blocks : Slice (Array Std.U8 64#usize))
    (outputs : Slice (Array Std.U8 16#usize)) (same_length : outputs.length = blocks.length) (few : blocks.length < 4) :
    arm_tweakable.hash_last_blocks self blocks outputs ⦃ hashed =>
      List.Forall₂ (HashedFrom start) blocks.val hashed.val ⦄ := by
  unfold arm_tweakable.hash_last_blocks
  simp only [Slice.len_val]
  rcases (by omega : blocks.length = 0 ∨ blocks.length = 1 ∨ blocks.length = 2 ∨ blocks.length = 3) with
    none | one | two | three
  · have empty : blocks.val = [] := List.length_eq_zero_iff.mp none
    have empty_outputs : outputs.val = [] := List.length_eq_zero_iff.mp (same_length.trans none)
    simp only [none, WP.spec_ok, empty, empty_outputs]
    exact List.Forall₂.nil
  · obtain ⟨b0, blocks_are⟩ : ∃ b0, blocks.val = [b0] := List.length_eq_one_iff.mp one
    have r0 := slice_read blocks 0#usize b0 (by rw [blocks_are]; rfl)
    simp only [one, r0, bind_ok]
    apply WP.spec_mono (hash_blocks_spec self start start_is _ outputs (by rw [same_length, one]; simp))
    intro hashed good
    rw [Array.make_val] at good
    rw [blocks_are]
    exact good
  · obtain ⟨b0, b1, blocks_are⟩ : ∃ b0 b1, blocks.val = [b0, b1] := List.length_eq_two.mp two
    have r0 := slice_read blocks 0#usize b0 (by rw [blocks_are]; rfl)
    have r1 := slice_read blocks 1#usize b1 (by rw [blocks_are]; rfl)
    simp only [two, r0, r1, bind_ok]
    apply WP.spec_mono (hash_blocks_spec self start start_is _ outputs (by rw [same_length, two]; simp))
    intro hashed good
    rw [Array.make_val] at good
    rw [blocks_are]
    exact good
  · obtain ⟨b0, b1, b2, blocks_are⟩ : ∃ b0 b1 b2, blocks.val = [b0, b1, b2] := List.length_eq_three.mp three
    have r0 := slice_read blocks 0#usize b0 (by rw [blocks_are]; rfl)
    have r1 := slice_read blocks 1#usize b1 (by rw [blocks_are]; rfl)
    have r2 := slice_read blocks 2#usize b2 (by rw [blocks_are]; rfl)
    simp only [three, r0, r1, r2, bind_ok]
    apply WP.spec_mono (hash_blocks_spec self start start_is _ outputs (by rw [same_length, three]; simp))
    intro hashed good
    rw [Array.make_val] at good
    rw [blocks_are]
    exact good

/-- **The engine hashes each block from the state**, into the output at its place. -/
theorem hash_all_blocks_spec (self : arm_hashes.Start) (start : HashWords)
    (start_is : Arm.hashOf self.abcd self.efgh = start) (blocks : Slice (Array Std.U8 64#usize))
    (outputs : Slice (Array Std.U8 16#usize)) (same_length : outputs.length = blocks.length) :
    arm_tweakable.hash_all_blocks self blocks outputs ⦃ hashed => FirstHashed start blocks hashed blocks.length ⦄ := by
  have lengths : outputs.val.length = blocks.val.length := same_length
  obtain ⟨giveBack, chunks_are, gives⟩ := as_chunks_mut_gives 4#usize outputs (by simp)
  unfold arm_tweakable.hash_all_blocks arm_tweakable.hash_all_blocks_loop
  simp only [as_chunks_is 4#usize blocks (by simp), chunks_are, bind_ok, uncurry_apply_pair]
  have groups_count : (Slice.len (wholeChunks 4#usize blocks)).val = (wholeChunks 4#usize outputs).val.length := by
    rw [Slice.len_val, Slice.length, wholeChunks_length, wholeChunks_length, lengths]
  apply WP.spec_bind (every_place_of_slice (fun place _ after => ∀ group : Array (Array Std.U8 64#usize) 4#usize,
    (wholeChunks 4#usize blocks).val[place]? = some group →
      List.Forall₂ (HashedFrom start) group.val after.val) _ _ ?turn ?stop)
  case turn =>
    intro current index before _ current_is start_is_there
    have inside : index.val < (Slice.len (wholeChunks 4#usize blocks)).val := by
      rw [groups_count]; exact (List.getElem?_eq_some_iff.mp start_is_there).1
    have below : index < Slice.len (wholeChunks 4#usize blocks) := by scalar_tac
    obtain ⟨next, next_is, next_value⟩ := next_index index _ inside
    have group_there := List.getElem?_eq_getElem (l := (wholeChunks 4#usize blocks).val) (i := index.val)
      (by rw [Slice.len_val] at inside; exact inside)
    unfold arm_tweakable.hash_all_blocks_loop.body
    simp only [below, ↓reduceIte, slice_read _ _ _ group_there, slice_read_mut _ _ _ current_is, bind_ok,
      uncurry_apply_pair, lift, Array.to_slice_mut]
    have four : (Array.to_slice before).length = (4#usize).val := by simp [Array.to_slice]
    apply WP.spec_bind (hash_blocks_spec self start start_is _ (Array.to_slice before) four)
    intro after after_good
    simp only [next_is, bind_ok, WP.spec_ok]
    refine ⟨_, _, rfl, next_value, fun other other_is => ?_⟩
    rw [group_there] at other_is
    cases other_is
    have length : after.val.length = (4#usize).val := by rw [← after_good.length_eq]; simp
    rw [Array.from_slice_val _ _ length]
    exact after_good
  case stop =>
    intro current index _ past
    have not_below : ¬ index < Slice.len (wholeChunks 4#usize blocks) := by
      have : (wholeChunks 4#usize outputs).length = (wholeChunks 4#usize outputs).val.length := rfl
      scalar_tac
    unfold arm_tweakable.hash_all_blocks_loop.body
    simp only [not_below, ↓reduceIte, WP.spec_ok]
  rintro groups ⟨groups_length, groups_are⟩
  have same_count : groups.val.length = (wholeChunks 4#usize blocks).val.length := by
    have : groups.val.length = (wholeChunks 4#usize outputs).val.length := groups_length
    rw [this, wholeChunks_length, wholeChunks_length, lengths]
  have groups_good := related_of_places
    (fun one two => List.Forall₂ (HashedFrom start) one.val two.val) _ groups.val same_count
    (fun place group group_is => by
      have inside : place < (wholeChunks 4#usize outputs).val.length := by
        rw [wholeChunks_length, lengths, ← wholeChunks_length]
        exact (List.getElem?_eq_some_iff.mp group_is).1
      obtain ⟨after, after_is, after_good⟩ := groups_are place _ (List.getElem?_eq_getElem inside)
      exact ⟨after, after_is, after_good group group_is⟩)
  have left (items : List (Array Std.U8 64#usize)) : (items.drop (4 * (items.length / 4))).length < 4 := by
    rw [List.length_drop]; omega
  apply WP.spec_bind (hash_last_blocks_spec self start start_is (afterChunks 4#usize blocks) (afterChunks 4#usize outputs)
    (by simp [afterChunks, lengths]) (by simpa [afterChunks] using left blocks.val))
  intro after after_good
  simp only [WP.spec_ok]
  have all_good := joined_related _ _ _ _ _ groups_good after_good
  rw [chunks_join] at all_good
  apply firstHashed_of_related
  rw [gives groups after (by rw [← all_good.length_eq, lengths])]
  exact all_good

end ShrincsProofs.Rust.ArmHashes
