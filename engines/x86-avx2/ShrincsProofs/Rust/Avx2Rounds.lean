/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

The compression of FIPS 180-4 on eight blocks at once, as Aeneas translated `src/avx2_hashes.rs`. Eight registers hold
eight states, one at each place; sixteen registers hold the last sixteen words of eight schedules, `W_t` in the register
`t % 16`.
-/
import ShrincsProofs.Rust.Avx2Values
import ShrincsProofs.Rust.RoundsByNumber

open Aeneas Aeneas.Std Result
open ShrincsProofs.Spec.Sha256 ShrincsProofs.Spec.Instructions ShrincsProofs.Rust.Bytes ShrincsProofs.Rust.Chunks
open ShrincsProofs.Rust.Copies ShrincsProofs.Rust.RoundsByNumber ShrincsProofs.Rust.Avx2Vectors
  ShrincsProofs.Rust.Avx2Values ShrincsProofs.Rust.Loops

namespace ShrincsProofs.Rust.Avx2Rounds

open bitcoin2050_shrincs

/-- The register number `index`. -/
def registerAt {length : Std.Usize} (registers : Array Avx2.Register length) (index : Nat) : Avx2.Register :=
  registers.val.getD index 0

/-- The variables that eight registers hold at one place. -/
def stateAt (state : Array Avx2.Register 8#usize) (place : Nat) : HashWords :=
  let word (index : Nat) := Avx2.dword (registerAt state index) place
  ⟨word 0, word 1, word 2, word 3, word 4, word 5, word 6, word 7⟩

/-- The states after the first `count` rounds of each block. -/
def AfterRounds (start : Nat → HashWords) (block : Nat → List Word) (count : Nat)
    (state : Array Avx2.Register 8#usize) : Prop :=
  ∀ place, place < 8 → stateAt state place = after (start place) (block place) count

/-- A register that holds `W_t` of each block. -/
def Scheduled (block : Nat → List Word) (t : Nat) (register : Avx2.Register) : Prop :=
  Each register fun place => wordAt (block place) t

/-- The sixteen registers hold the sixteen words of the schedules that come before `W_count`. -/
def Rolled (block : Nat → List Word) (count : Nat) (words : Array Avx2.Register 16#usize) : Prop :=
  ∀ t, t < count → count ≤ t + 16 → Scheduled block t (registerAt words (t % 16))

theorem register_read {length : Std.Usize} (registers : Array Avx2.Register length) (index : Std.Usize)
    (inside : index.val < length.val) : Array.index_usize registers index = ok (registerAt registers index.val) := by
  have there : registers.val[index.val]? = some (registers.val[index.val]'(by simpa using inside)) :=
    List.getElem?_eq_getElem _
  rw [array_read registers index _ there, registerAt, List.getD_eq_getElem?_getD, there, Option.getD_some]

theorem register_written {length : Std.Usize} (registers : Array Avx2.Register length) (index : Std.Usize)
    (register : Avx2.Register) (inside : index.val < length.val) :
    ∃ written, Array.update registers index register = ok written ∧ ∀ place, place < length.val →
      registerAt written place = if place = index.val then register else registerAt registers place := by
  have there : registers.val[index.val]? = some (registers.val[index.val]'(by simpa using inside)) :=
    List.getElem?_eq_getElem _
  refine ⟨_, array_write registers index _ register there, fun place small => ?_⟩
  have length_is : registers.val.length = length.val := by simp
  rw [registerAt, registerAt, Array.set_val_eq, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_set]
  by_cases same : place = index.val
  · rw [ite_eq_left same.symm, ite_eq_left same, ite_eq_left (by omega)]; rfl
  · rw [ite_eq_right (fun wrong => same wrong.symm), ite_eq_right same]

theorem block_words : sha256_portable.BLOCK_WORDS = ok 16#usize := by
  simp only [sha256_portable.BLOCK_WORDS, params.SHA256_BLOCK_SIZE_BYTES, sha256_portable.WORD_SIZE_BYTES]
  rfl

/-! ## One round, one word -/

theorem next_state_spec (state : Array Avx2.Register 8#usize) (added : Avx2.Register) (constant word : Nat → Word)
    (added_is : Each added fun place => word place + constant place) :
    avx2_hashes.next_state state added ⦃ next => ∀ place, place < 8 →
      stateAt next place = round (stateAt state place) (constant place) (word place) ⦄ := by
  obtain ⟨a, b, c, d, e, f, g, h, rfl⟩ := eight_elements state
  have read (place : Std.Usize) (value : Avx2.Register) :=
    read_place (length := 8#usize) [a, b, c, d, e, f, g, h] rfl place value
  unfold avx2_hashes.next_state
  simp only [read 0#usize a rfl, read 1#usize b rfl, read 2#usize c rfl, read 3#usize d rfl, read 4#usize e rfl,
    read 5#usize f rfl, read 6#usize g rfl, read 7#usize h rfl, bind_ok]
  apply WP.spec_bind (sum_each _ _); intro s1 s1_is
  apply WP.spec_bind (choose_each _ _ _); intro s2 s2_is
  apply WP.spec_bind (sum_each _ _); intro s3 s3_is
  apply WP.spec_bind (big_sigma_1_each _); intro s4 s4_is
  apply WP.spec_bind (sum_each _ _); intro s5 s5_is
  apply WP.spec_bind (majority_each _ _ _); intro s6 s6_is
  apply WP.spec_bind (big_sigma_0_each _); intro s7 s7_is
  apply WP.spec_bind (sum_each _ _); intro s8 s8_is
  apply WP.spec_bind (sum_each _ _); intro s9 s9_is
  apply WP.spec_bind (sum_each _ _); intro s10 s10_is
  simp only [WP.spec_ok]
  intro place inside
  simp only [stateAt, registerAt, Array.make_val, List.getD_cons_zero, List.getD_cons_succ, round, s10_is place inside,
    s9_is place inside, s8_is place inside, s7_is place inside, s6_is place inside, s5_is place inside,
      s4_is place inside,
    s3_is place inside, s2_is place inside, s1_is place inside, added_is place inside, HashWords.mk.injEq, and_true,
      true_and]
  constructor <;> ac_rfl

theorem next_word_spec (block : Nat → List Word) (t : Nat) (from_16 : 16 ≤ t) (inside : t < 64)
    (sixteen : ∀ place, (block place).length = 16) (both seven two : Avx2.Register)
    (both_is : Each both fun place => wordAt (block place) (t - 16) + smallSigma0 (wordAt (block place) (t - 15)))
    (seven_is : Scheduled block (t - 7) seven) (two_is : Scheduled block (t - 2) two) :
    avx2_hashes.next_word both seven two ⦃ next => Scheduled block t next ⦄ := by
  unfold avx2_hashes.next_word
  apply WP.spec_bind (sum_each _ _); intro s1 s1_is
  apply WP.spec_bind (small_sigma_1_each _); intro s2 s2_is
  apply WP.spec_mono (sum_each _ _); intro next next_is place small
  have sum : ∀ sixteen_back fifteen seven_back two_back : Word, sixteen_back + fifteen + seven_back + two_back
      = two_back + seven_back + fifteen + sixteen_back := by intros; ac_rfl
  refine (next_is place small).trans ?_
  dsimp only
  rw [s1_is place small, s2_is place small]
  dsimp only
  rw [both_is place small, seven_is place small, two_is place small]
  refine (sum _ _ _ _).trans ?_
  exact (wordAt_next _ (sixteen place) t from_16 inside).symm

/-- **One round**, with what comes after it in the program. -/
theorem one_round {answer : Type} {start : Nat → HashWords} {block : Nat → List Word} {length : Std.Usize}
    {words : Array Avx2.Register length} {state : Array Avx2.Register 8#usize} {index first : Std.Usize} {count : Nat}
    {rest : Avx2.Register → Array Avx2.Register 8#usize → Result answer} {post : answer → Prop}
    (rounds_done : AfterRounds start block count state) (held : Scheduled block count (registerAt words index.val))
    (inside : index.val < length.val) (number : first.val + index.val = count) (some_left : count < 64)
    (next : ∀ state, AfterRounds start block (count + 1) state → rest (registerAt words index.val) state ⦃ post ⦄) :
    (do
      let word ← Array.index_usize words index
      let number ← first + index
      let constant ← avx2_vectors.round_constant number
      let added ← avx2_vectors.sum word constant
      let state ← avx2_hashes.next_state state added
      rest word state) ⦃ post ⦄ := by
  have bounded : first.val + index.val ≤ Usize.max := by scalar_tac
  obtain ⟨place, place_is, place_value⟩ := value_of_spec (Usize.add_spec bounded)
  simp only [register_read words index inside, bind_ok, place_is]
  apply WP.spec_bind (round_constant_each place (by omega)); intro constant constant_is
  apply WP.spec_bind (sum_each _ _); intro added added_is
  apply WP.spec_bind (next_state_spec state added (fun _ => roundConstants.getD count 0)
    (fun place => wordAt (block place) count)
    (fun place small => by
      simp only [added_is place small, held place small, constant_is place small, place_value, number]))
  intro after_it after_is
  exact next after_it fun place small => by rw [after_is place small, rounds_done place small]; rfl

/-- One round whose word is among the last sixteen, and whose number the program already has. -/
theorem one_numbered_round {answer : Type} {start : Nat → HashWords} {block : Nat → List Word}
    {words : Array Avx2.Register 16#usize} {state : Array Avx2.Register 8#usize} {index number : Std.Usize}
      {count : Nat}
    {rest : Avx2.Register → Array Avx2.Register 8#usize → Result answer} {post : answer → Prop} (many : Nat)
    (rolled : Rolled block many words) (rounds_done : AfterRounds start block count state)
    (bounds : count < many ∧ many ≤ count + 16 ∧ index.val = count % 16 ∧ number.val = count ∧ count < 64)
    (next : ∀ state, AfterRounds start block (count + 1) state → rest (registerAt words index.val) state ⦃ post ⦄) :
    (do
      let word ← Array.index_usize words index
      let constant ← avx2_vectors.round_constant number
      let added ← avx2_vectors.sum word constant
      let state ← avx2_hashes.next_state state added
      rest word state) ⦃ post ⦄ := by
  have held := rolled count bounds.1 bounds.2.1
  rw [← bounds.2.2.1] at held
  simp only [register_read words index (by have : (16#usize).val = 16 := rfl; omega), bind_ok]
  apply WP.spec_bind (round_constant_each number (by omega)); intro constant constant_is
  apply WP.spec_bind (sum_each _ _); intro added added_is
  apply WP.spec_bind (next_state_spec state added (fun _ => roundConstants.getD count 0)
    (fun place => wordAt (block place) count)
    (fun place small => by
      simp only [added_is place small, held place small, constant_is place small, bounds.2.2.2.1]))
  intro after_it after_is
  exact next after_it fun place small => by rw [after_is place small, rounds_done place small]; rfl

/-- One round whose word is among the last sixteen. -/
theorem one_rolled_round {answer : Type} {start : Nat → HashWords} {block : Nat → List Word}
    {words : Array Avx2.Register 16#usize} {state : Array Avx2.Register 8#usize} {index first : Std.Usize} {count : Nat}
    {rest : Avx2.Register → Array Avx2.Register 8#usize → Result answer} {post : answer → Prop} (many : Nat)
    (rolled : Rolled block many words) (rounds_done : AfterRounds start block count state)
    (bounds : count < many ∧ many ≤ count + 16 ∧ index.val = count % 16 ∧ first.val + index.val = count ∧ count < 64)
    (next : ∀ state, AfterRounds start block (count + 1) state → rest (registerAt words index.val) state ⦃ post ⦄) :
    (do
      let word ← Array.index_usize words index
      let number ← first + index
      let constant ← avx2_vectors.round_constant number
      let added ← avx2_vectors.sum word constant
      let state ← avx2_hashes.next_state state added
      rest word state) ⦃ post ⦄ := by
  refine one_round rounds_done ?_ (by have : (16#usize).val = 16 := rfl; omega) bounds.2.2.2.1 bounds.2.2.2.2 next
  rw [bounds.2.2.1]
  exact rolled count bounds.1 bounds.2.1

/-- **One word of the schedules**, written over the one that no round needs any more. -/
theorem one_word_at {answer : Type} {block : Nat → List Word} {words : Array Avx2.Register 16#usize}
    {index one nine fourteen size : Std.Usize} {count : Nat} {rest : Array Avx2.Register 16#usize → Result answer}
    {post : answer → Prop} (sixteen : ∀ place, (block place).length = 16) (rolled : Rolled block count words)
    (size_is : size = 16#usize) (bounds : 16 ≤ count ∧ count < 64 ∧ index.val = count % 16)
    (others : one.val = index.val + 1 ∧ nine.val = index.val + 9 ∧ fourteen.val = index.val + 14)
    (next : ∀ words, Rolled block (count + 1) words → rest words ⦃ post ⦄) :
    (do
      let sixteen_back ← Array.index_usize words index
      let place ← one % size
      let fifteen_back ← Array.index_usize words place
      let mixed ← avx2_vectors.small_sigma_0 fifteen_back
      let both ← avx2_vectors.sum sixteen_back mixed
      let place ← nine % size
      let seven_back ← Array.index_usize words place
      let place ← fourteen % size
      let two_back ← Array.index_usize words place
      let word ← avx2_hashes.next_word both seven_back two_back
      let words ← Array.update words index word
      rest words) ⦃ post ⦄ := by
  have length : (16#usize).val = 16 := rfl
  have rest_of (number : Std.Usize) : ∃ place : Std.Usize, number % size = ok place ∧ place.val = number.val % 16 := by
    obtain ⟨place, place_is, value⟩ := value_of_spec (Usize.rem_spec number (y := size) (by rw [size_is]; decide))
    exact ⟨place, place_is, by rw [value, size_is, length]⟩
  obtain ⟨p1, p1_is, p1_value⟩ := rest_of one
  obtain ⟨p9, p9_is, p9_value⟩ := rest_of nine
  obtain ⟨p14, p14_is, p14_value⟩ := rest_of fourteen
  have back (distance : Nat) (small : 1 ≤ distance ∧ distance ≤ 16) :
      Scheduled block (count - distance) (registerAt words ((count - distance) % 16)) := rolled _ (by omega) (by omega)
  have back16 := back 16 (by omega)
  have back15 := back 15 (by omega)
  have back7 := back 7 (by omega)
  have back2 := back 2 (by omega)
  rw [show (count - 16) % 16 = index.val by omega] at back16
  rw [show (count - 15) % 16 = p1.val by omega] at back15
  rw [show (count - 7) % 16 = p9.val by omega] at back7
  rw [show (count - 2) % 16 = p14.val by omega] at back2
  simp only [p1_is, p9_is, p14_is, bind_ok, register_read words index (by omega), register_read words p1 (by omega),
    register_read words p9 (by omega), register_read words p14 (by omega)]
  apply WP.spec_bind (small_sigma_0_each _); intro mixed mixed_is
  apply WP.spec_bind (sum_each _ _); intro both both_is
  apply WP.spec_bind (next_word_spec block count bounds.1 bounds.2.1 sixteen both _ _
    (fun place small => by
      simp only [both_is place small, mixed_is place small, back16 place small, back15 place small]) back7 back2)
  intro word word_is
  obtain ⟨written, written_is, registers⟩ := register_written words index word (by omega)
  simp only [written_is, bind_ok]
  refine next written fun t before recent => ?_
  rw [registers _ (by omega)]
  by_cases newest : t = count
  · rw [newest, ite_eq_left bounds.2.2.symm]; exact word_is
  · rw [ite_eq_right (by omega)]; exact rolled t (by omega) (by omega)

theorem one_word {answer : Type} {block : Nat → List Word} {words : Array Avx2.Register 16#usize}
    {index size : Std.Usize} {count : Nat} {rest : Array Avx2.Register 16#usize → Result answer}
    {post : answer → Prop} (sixteen : ∀ place, (block place).length = 16) (rolled : Rolled block count words)
    (size_is : size = 16#usize) (bounds : 16 ≤ count ∧ count < 64 ∧ index.val = count % 16)
    (next : ∀ words, Rolled block (count + 1) words → rest words ⦃ post ⦄) :
    (do
      let sixteen_back ← Array.index_usize words index
      let number ← index + 1#usize
      let place ← number % size
      let fifteen_back ← Array.index_usize words place
      let mixed ← avx2_vectors.small_sigma_0 fifteen_back
      let both ← avx2_vectors.sum sixteen_back mixed
      let number ← index + 9#usize
      let place ← number % size
      let seven_back ← Array.index_usize words place
      let number ← index + 14#usize
      let place ← number % size
      let two_back ← Array.index_usize words place
      let word ← avx2_hashes.next_word both seven_back two_back
      let words ← Array.update words index word
      rest words) ⦃ post ⦄ := by
  have sum_of (more : Std.Usize) (small : more.val ≤ 14) : ∃ number : Std.Usize,
    index + more = ok number ∧ number.val = index.val + more.val :=
    value_of_spec (Usize.add_spec (by scalar_tac))
  obtain ⟨n1, n1_is, n1_value⟩ := sum_of 1#usize (by decide)
  obtain ⟨n9, n9_is, n9_value⟩ := sum_of 9#usize (by decide)
  obtain ⟨n14, n14_is, n14_value⟩ := sum_of 14#usize (by decide)
  simp only [n1_is, n9_is, n14_is, bind_ok]
  exact one_word_at sixteen rolled size_is bounds ⟨n1_value, n9_value, n14_value⟩ next

/-! ## Sixteen of each, and the whole block -/

theorem no_round {start : Nat → HashWords} {block : Nat → List Word} (state : Array Avx2.Register 8#usize)
    (start_is : ∀ place, place < 8 → stateAt state place = start place) : AfterRounds start block 0 state := start_is

/-- Sixteen registers that hold the blocks hold the first words of their schedules. -/
theorem rolled_block (block : Nat → List Word) (sixteen : ∀ place, (block place).length = 16)
    (words : Array Avx2.Register 16#usize) (words_are : ∀ place, place < 8 → wordsAt words.val place = block place) :
    Rolled block 16 words := by
  intro t before _ place small
  have inside : t < words.val.length := by simpa using before
  dsimp only
  rw [wordAt_first _ t (by rw [sixteen]; exact before), ← words_are place small, Nat.mod_eq_of_lt before, registerAt,
    wordsAt, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem inside]
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finish_loop_spec (start : Nat → HashWords) (block : Nat → List Word)
    (sixteen : ∀ place, (block place).length = 16)
    (state : Array Avx2.Register 8#usize) (words : Array Avx2.Register 16#usize) (first size : Std.Usize)
    (size_is : size = 16#usize) (first_is : first.val = 32) (rolled : Rolled block 32 words)
    (rounds_done : AfterRounds start block 32 state) :
    avx2_hashes.finish_from_round_32_loop size state words first ⦃ last => AfterRounds start block 64 last ⦄ := by
  unfold avx2_hashes.finish_from_round_32_loop
  apply loop.spec_decr_nat (fun current => 64 - current.2.2.val)
    (fun current => (current.2.2.val = 32 ∨ current.2.2.val = 48 ∨ current.2.2.val = 64) ∧
      Rolled block current.2.2.val current.2.1 ∧ AfterRounds start block current.2.2.val current.1)
  · rintro ⟨state, words, first⟩ ⟨turns, rolled, done⟩
    dsimp only at turns rolled done ⊢
    unfold avx2_hashes.finish_from_round_32_loop.body
    by_cases more : first.val < 64
    · have below : first < avx2_hashes.ROUND_COUNT := by simp only [global_simps]; scalar_tac
      simp only [below, ite_true]
      have whole : first.val % 16 = 0 ∧ 16 ≤ first.val ∧ first.val + 16 ≤ 64 := by omega
      generalize count_is : first.val = count at rolled done whole
      have number (k : Nat) (small : k < 16) : (count + k) % 16 = k := by omega
      have mark := number
      iterate 16
        refine one_word sixteen rolled size_is (by clear rolled done number mark; scalar_tac) ?_
        clear rolled
        intro words rolled
      have all := rolled
      iterate 16
        refine one_rolled_round _ rolled done (by clear rolled all done number mark; scalar_tac) ?_
        clear done
        intro state done
      obtain ⟨next, next_is, next_value⟩ := value_of_spec (Usize.add_spec (x := first) (y := size)
        (by rw [size_is]; scalar_tac))
      have next_value : next.val = count + 16 := by rw [next_value, size_is, count_is]; rfl
      simp only [next_is, bind_ok, WP.spec_ok]
      rw [next_value]
      exact ⟨⟨by omega, rolled, done⟩, by omega⟩
    · have past : ¬ first < avx2_hashes.ROUND_COUNT := by simp only [global_simps]; scalar_tac
      simp only [past, ite_false, WP.spec_ok]
      rwa [show first.val = 64 by omega] at done
  · exact ⟨Or.inl first_is, by rw [first_is]; exact rolled, by rw [first_is]; exact rounds_done⟩

/-! ## The end of a block -/

/-- Step 4 of the standard, in each place. -/
theorem add_states_spec (state before : Array Avx2.Register 8#usize) :
    avx2_hashes.add_states state before ⦃ total => ∀ place, place < 8 → stateAt total place
      = let words := stateAt state place; let hash := stateAt before place
        ⟨words.a + hash.a, words.b + hash.b, words.c + hash.c, words.d + hash.d, words.e + hash.e, words.f + hash.f,
          words.g + hash.g, words.h + hash.h⟩ ⦄ := by
  have length : (8#usize).val = 8 := rfl
  unfold avx2_hashes.add_states avx2_hashes.add_states_loop
  apply WP.spec_mono (every_place_of_array (fun word old new => ∀ place, place < 8 →
    Avx2.dword new place = Avx2.dword old place + Avx2.dword (registerAt before word) place) _ _ ?_ ?_)
  · intro total each place small
    have word (index : Nat) (inside : index < 8) : Avx2.dword (registerAt total index) place
        = Avx2.dword (registerAt state index) place + Avx2.dword (registerAt before index) place := by
      have there : state.val[index]? = some (state.val[index]'(by simpa using inside)) := List.getElem?_eq_getElem _
      obtain ⟨new, new_is, good⟩ := each index _ there
      rw [registerAt, List.getD_eq_getElem?_getD, new_is, registerAt, List.getD_eq_getElem?_getD, there]
      exact good place small
    simp only [stateAt, word 0 (by omega), word 1 (by omega), word 2 (by omega), word 3 (by omega), word 4 (by omega),
      word 5 (by omega), word 6 (by omega), word 7 (by omega)]
  · intro current word old inside current_is _
    have below : word < sha256_portable.STATE_WORDS := by simp only [global_simps]; scalar_tac
    obtain ⟨next, next_is, next_value⟩ := next_index word 8#usize inside
    obtain ⟨total, total_is, total_each⟩ := value_of_spec (sum_each old (registerAt before word.val))
    unfold avx2_hashes.add_states_loop.body
    simp only [below, ite_true, array_read _ _ _ current_is, register_read before word inside, bind_ok, total_is,
      array_write current word _ _ current_is, next_is, WP.spec_ok]
    exact ⟨_, _, rfl, next_value, total_each⟩
  · intro current word beyond
    have past : ¬ word < sha256_portable.STATE_WORDS := by simp only [global_simps]; scalar_tac
    unfold avx2_hashes.add_states_loop.body
    simp only [past, ite_false, WP.spec_ok]

/-- Step 4 after the 64 rounds is the hash value after the block. -/
theorem compressed (start : Nat → HashWords) (block : Nat → List Word) (sixteen : ∀ place, (block place).length = 16)
    (before state : Array Avx2.Register 8#usize) (before_is : ∀ place, place < 8 → stateAt before place = start place)
    (rounds_done : AfterRounds start block 64 state) :
    avx2_hashes.add_states state before ⦃ total =>
      ∀ place, place < 8 → stateAt total place = compress (start place) (block place) ⦄ := by
  apply WP.spec_mono (add_states_spec state before)
  intro total total_is place small
  rw [total_is place small, rounds_done place small, before_is place small, after_all _ _ (sixteen place)]
  rfl

theorem first_half_spec (state : Array Avx2.Register 8#usize) :
    avx2_hashes.first_half state ⦃ values => ∀ place,
      valueAt values place = (digestBytes (stateAt state place)).take 16 ⦄ := by
  unfold avx2_hashes.first_half
  simp only [register_read state 0#usize (by decide), register_read state 1#usize (by decide),
    register_read state 2#usize (by decide), register_read state 3#usize (by decide), bind_ok, WP.spec_ok]
  intro place
  have cut (w0 w1 w2 w3 : Word) (others : List Nat) :
    (bigEndian 4 w0.toNat ++ (bigEndian 4 w1.toNat ++ (bigEndian 4 w2.toNat
      ++ (bigEndian 4 w3.toNat ++ others)))).take 16
      = bigEndian 4 w0.toNat ++ (bigEndian 4 w1.toNat ++ (bigEndian 4 w2.toNat ++ bigEndian 4 w3.toNat)) := by
    have whole : (bigEndian 4 w0.toNat ++
      (bigEndian 4 w1.toNat ++ (bigEndian 4 w2.toNat ++ bigEndian 4 w3.toNat))).length = 16 := by
      simp [bigEndian_length]
    rw [← List.take_left' whole (l₂ := others)]
    simp only [List.append_assoc]
  simp only [digestBytes, stateAt, List.flatMap_cons, cut]
  simp only [valueAt, wordsAt, Array.make_val, List.map_cons, List.map_nil, wordBytes, List.flatMap_cons,
    List.flatMap_nil,
    List.append_nil]
  rfl

/-- **From round 32 to the end**: the first sixteen bytes of the hash value after each block. -/
theorem finish_from_round_32_spec (start : Nat → HashWords) (block : Nat → List Word)
    (sixteen : ∀ place, (block place).length = 16) (from_ : avx2_hashes.Start) (state : Array Avx2.Register 8#usize)
    (words : Array Avx2.Register 16#usize) (start_is : ∀ place, place < 8 → stateAt from_.state place = start place)
    (rolled : Rolled block 32 words) (rounds_done : AfterRounds start block 32 state) :
    avx2_hashes.finish_from_round_32 from_ state words ⦃ values => ∀ place, place < 8 →
      valueAt values place = (digestBytes (compress (start place) (block place))).take 16 ⦄ := by
  have twice : 2#usize * 16#usize = ok 32#usize := by
    obtain ⟨product, product_is, value⟩ := value_of_spec (Usize.mul_spec (x := 2#usize) (y := 16#usize) (by scalar_tac))
    rw [product_is, show product = 32#usize by scalar_tac]
  unfold avx2_hashes.finish_from_round_32
  simp only [block_words, bind_ok, twice]
  apply WP.spec_bind (finish_loop_spec start block sixteen state words 32#usize 16#usize rfl rfl rolled rounds_done)
  intro last last_done
  apply WP.spec_bind (compressed start block sixteen from_.state last start_is last_done)
  intro total total_is
  apply WP.spec_mono (first_half_spec total)
  intro values values_are place small
  rw [values_are place, total_is place small]

/-! ## A whole block, from its words -/

theorem from_zero (number : Std.Usize) : 0#usize + number = ok number := by
  obtain ⟨same, same_is, value⟩ := value_of_spec (Usize.add_spec (x := 0#usize) (y := number) (by scalar_tac))
  rw [same_is, show same = number by scalar_tac]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem after_blocks_loop_spec (start : Nat → HashWords) (block : Nat → List Word)
    (sixteen : ∀ place, (block place).length = 16) (one nine fourteen size first : Std.Usize)
    (words : Array Avx2.Register 16#usize) (state : Array Avx2.Register 8#usize) (size_is : size = 16#usize)
    (others : one.val = 1 ∧ nine.val = 9 ∧ fourteen.val = 14) (first_is : first.val = 16)
    (rolled : Rolled block 16 words) (rounds_done : AfterRounds start block 16 state) :
    avx2_hashes.Start.after_blocks_loop one nine fourteen size words state first ⦃ last =>
      AfterRounds start block 64 last ⦄ := by
  unfold avx2_hashes.Start.after_blocks_loop
  apply loop.spec_decr_nat (fun current => 64 - current.2.2.val)
    (fun current => (current.2.2.val = 16 ∨ current.2.2.val = 32 ∨ current.2.2.val = 48 ∨ current.2.2.val = 64) ∧
      Rolled block current.2.2.val current.1 ∧ AfterRounds start block current.2.2.val current.2.1)
  · rintro ⟨words, state, first⟩ ⟨turns, rolled, done⟩
    dsimp only at turns rolled done ⊢
    unfold avx2_hashes.Start.after_blocks_loop.body
    by_cases more : first.val < 64
    · have below : first < avx2_hashes.ROUND_COUNT := by simp only [global_simps]; scalar_tac
      simp only [below, ite_true]
      have whole : first.val % 16 = 0 ∧ 16 ≤ first.val ∧ first.val + 16 ≤ 64 := by omega
      generalize count_is : first.val = count at rolled done whole
      have zero : (0#usize).val = 0 := rfl
      refine one_word_at sixteen rolled size_is (by clear rolled done; scalar_tac) (by rw [zero]; omega) ?_
      clear rolled
      intro words rolled
      iterate 15
        refine one_word sixteen rolled size_is (by clear rolled done; scalar_tac) ?_
        clear rolled
        intro words rolled
      have all := rolled
      iterate 16
        refine one_rolled_round _ rolled done (by clear rolled all done; scalar_tac) ?_
        clear done
        intro state done
      obtain ⟨next, next_is, next_value⟩ := value_of_spec (Usize.add_spec (x := first) (y := size)
        (by rw [size_is]; scalar_tac))
      have next_value : next.val = count + 16 := by rw [next_value, size_is, count_is]; rfl
      simp only [next_is, bind_ok, WP.spec_ok]
      rw [next_value]
      exact ⟨⟨by omega, rolled, done⟩, by omega⟩
    · have past : ¬ first < avx2_hashes.ROUND_COUNT := by simp only [global_simps]; scalar_tac
      simp only [past, ite_false, WP.spec_ok]
      rwa [show first.val = 64 by omega] at done
  · exact ⟨Or.inl first_is, by rw [first_is]; exact rolled, by rw [first_is]; exact rounds_done⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
/-- **One block more at each place**: the state of each becomes the one that `compress` gives. -/
theorem after_blocks_spec (from_ : avx2_hashes.Start) (words : Array Avx2.Register 16#usize) :
    avx2_hashes.Start.after_blocks from_ words ⦃ next => ∀ place, place < 8 →
      stateAt next.state place = compress (stateAt from_.state place) (wordsAt words.val place) ⦄ := by
  have sixteen (place : Nat) : (wordsAt words.val place).length = 16 := by simp [wordsAt]
  have rolled := rolled_block (wordsAt words.val) sixteen words (fun _ _ => rfl)
  have done := no_round (block := wordsAt words.val) from_.state (fun _ _ => rfl)
  unfold avx2_hashes.Start.after_blocks
  have after_rounds (state : Array Avx2.Register 8#usize)
    (done : AfterRounds (stateAt from_.state) (wordsAt words.val) 16 state) :
      (do
        let first ← sha256_portable.BLOCK_WORDS
        let last ← avx2_hashes.Start.after_blocks_loop 1#usize 9#usize 14#usize first words state first
        let total ← avx2_hashes.add_states last from_.state
        ok ({ state := total } : avx2_hashes.Start)) ⦃ next => ∀ place, place < 8 →
          stateAt next.state place = compress (stateAt from_.state place) (wordsAt words.val place) ⦄ := by
    simp only [block_words, bind_ok]
    apply WP.spec_bind (after_blocks_loop_spec _ _ sixteen 1#usize 9#usize 14#usize 16#usize 16#usize words state rfl
      ⟨rfl, rfl, rfl⟩ rfl rolled done)
    intro last last_done
    apply WP.spec_bind (compressed _ _ sixteen from_.state last (fun _ _ => rfl) last_done)
    intro total total_is
    simp only [WP.spec_ok]
    exact total_is
  simp only [from_zero, bind_ok]
  iterate 16
    refine one_numbered_round _ rolled done (by clear rolled done after_rounds; scalar_tac) ?_
    clear done
    intro state done
  exact after_rounds state done

/-- The same state at each place. -/
theorem load_spec (state : Array Std.U32 8#usize) :
    avx2_hashes.Start.load state ⦃ start => ∀ place, place < 8 → stateAt start.state place = Sha256.hashWordsOf state ⦄
      := by
  unfold avx2_hashes.Start.load avx2_hashes.Start.load_loop
  apply WP.spec_bind zero_each; intro empty _
  have length : (8#usize).val = 8 := rfl
  refine WP.spec_bind (every_place_of_array (fun word _ new => ∀ place, place < 8 →
    Avx2.dword new place = (state.val.getD word 0#u32).bv) _ _ ?_ ?_) ?_
  · intro current word old inside current_is _
    have below : word < sha256_portable.STATE_WORDS := by simp only [global_simps]; scalar_tac
    have there : state.val[word.val]? = some (state.val[word.val]'(by simpa using inside)) := List.getElem?_eq_getElem _
    obtain ⟨next, next_is, next_value⟩ := next_index word 8#usize inside
    obtain ⟨all, all_is, all_each⟩ := value_of_spec (repeated_each (state.val[word.val]'(by simpa using inside)))
    unfold avx2_hashes.Start.load_loop.body
    simp only [below, ite_true, array_read _ _ _ there, bind_ok, all_is, array_write current word _ _ current_is,
      next_is,
      WP.spec_ok]
    refine ⟨_, _, rfl, next_value, fun place small => ?_⟩
    rw [all_each place small, List.getD_eq_getElem?_getD, there]
    rfl
  · intro current word beyond
    have past : ¬ word < sha256_portable.STATE_WORDS := by simp only [global_simps]; scalar_tac
    unfold avx2_hashes.Start.load_loop.body
    simp only [past, ite_false, WP.spec_ok]
  · intro loaded each
    simp only [WP.spec_ok]
    intro place small
    have word (index : Nat) (inside : index < 8) :
        Avx2.dword (registerAt loaded index) place = (state.val.getD index 0#u32).bv := by
      obtain ⟨new, new_is, good⟩ := each index empty (by
        simp only [Array.repeat]; exact List.getElem?_replicate_of_lt inside)
      rw [registerAt, List.getD_eq_getElem?_getD, new_is]
      exact good place small
    simp only [stateAt, word 0 (by omega), word 1 (by omega), word 2 (by omega), word 3 (by omega), word 4 (by omega),
      word 5 (by omega), word 6 (by omega), word 7 (by omega)]
    rfl

/-- The output of the crate for each state: its first sixteen bytes. -/
theorem hashes_spec (start : avx2_hashes.Start) :
    avx2_hashes.Start.hashes start ⦃ values =>
      ∀ place, valueAt values place = (digestBytes (stateAt start.state place)).take 16 ⦄ := first_half_spec start.state

end ShrincsProofs.Rust.Avx2Rounds
