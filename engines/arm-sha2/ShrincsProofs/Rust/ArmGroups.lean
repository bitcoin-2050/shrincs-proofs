/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

Four hashes at once (`Group`, `hash_four_values` of `src/arm_hashes.rs`), as Aeneas translated it. The instructions for
SHA-256 take the words of one hash in one register; the rounds 4 to 7 are done here on plain vectors, one hash at each
place, because what these rounds have in common from one step of a chain to the next is done once.
-/
import ShrincsProofs.Rust.ArmVectors

open Aeneas Aeneas.Std Result
open ShrincsProofs.Spec ShrincsProofs.Spec.Sha256 ShrincsProofs.Spec.Instructions
open ShrincsProofs.Rust.Sha256 ShrincsProofs.Rust.Chunks ShrincsProofs.Rust.Copies ShrincsProofs.Rust.Loops
open ShrincsProofs.Rust.ArmRounds ShrincsProofs.Rust.ArmValues ShrincsProofs.Rust.ArmHashes
open ShrincsProofs.Rust.ArmMessages ShrincsProofs.Rust.ArmNodes ShrincsProofs.Rust.ArmVectors
open ShrincsProofs.Rust.TweakableHashes ShrincsProofs.Rust.Tails ShrincsProofs.Rust.RoundsByNumber ShrincsProofs.Rust.Bytes

namespace ShrincsProofs.Rust.ArmGroups

open bitcoin2050_shrincs

/-! ## The rounds 4 to 7 -/

/-- `K_t`. -/
def constantAt (t : Nat) : Word := roundConstants.getD t 0

/-- The variables of a head, after the round 3. -/
def headHash (head : arm_hashes.Head) : HashWords := Arm.hashOf head.abcd head.efgh

/-- The variables after the round 4, for the hash at one place. -/
def afterRound4 (head : arm_hashes.Head) (word4 : Arm.Register) (lane : Nat) : HashWords :=
  round (headHash head) (constantAt 4) (Arm.word word4 lane)

/-- What a group keeps for each of its four hashes: the word 4, the round 4, and the round 5 without its word. -/
structure GroupOf (head : arm_hashes.Head) (word4 : Arm.Register) (group : arm_hashes.Group) : Prop where
  word_is : group.word_4 = word4
  a_is : Each group.a_after_4 fun lane => (afterRound4 head word4 lane).a
  e_is : Each group.e_after_4 fun lane => (afterRound4 head word4 lane).e
  next_a : ∀ lane, lane < 4 → ∀ word5, Arm.word group.a_after_5_without_word lane + word5
    = (round (afterRound4 head word4 lane) (constantAt 5) word5).a
  next_e : ∀ lane, lane < 4 → ∀ word5, Arm.word group.e_after_5_without_word lane + word5
    = (round (afterRound4 head word4 lane) (constantAt 5) word5).e

theorem group_new_spec (head : arm_hashes.Head) (word4 : Arm.Register) :
    arm_hashes.Group.new head word4 ⦃ group => GroupOf head word4 group ⦄ := by
  unfold arm_hashes.Group.new
  apply WP.spec_bind (words_apart_spec head.abcd)
  rintro _ ⟨a, b, c, d, rfl, a_is, b_is, c_is, d_is⟩
  simp only [read_place [a, b, c, d] _ 0#usize a rfl, read_place [a, b, c, d] _ 1#usize b rfl,
    read_place [a, b, c, d] _ 2#usize c rfl, read_place [a, b, c, d] _ 3#usize d rfl, bind_ok]
  apply WP.spec_bind (words_apart_spec head.efgh)
  rintro _ ⟨e, f, g, h, rfl, e_is, f_is, g_is, h_is⟩
  simp only [read_place [e, f, g, h] _ 0#usize e rfl, read_place [e, f, g, h] _ 1#usize f rfl,
    read_place [e, f, g, h] _ 2#usize g rfl, read_place [e, f, g, h] _ 3#usize h rfl, bind_ok]
  apply WP.spec_bind (big_sigma_1_each _); intro part part_is
  apply WP.spec_bind (sum_each _ _); intro part1 part1_is
  apply WP.spec_bind (choose_each _ _ _); intro part2 part2_is
  apply WP.spec_bind (sum_each _ _); intro part3 part3_is
  apply WP.spec_bind (round_constant_each 4#usize (by simp)); intro part4 part4_is
  apply WP.spec_bind (sum_each _ _); intro part5 part5_is
  apply WP.spec_bind (sum_each _ _); intro addedIn4 addedIn4_is
  apply WP.spec_bind (big_sigma_0_each _); intro part6 part6_is
  apply WP.spec_bind (majority_each _ _ _); intro part7 part7_is
  apply WP.spec_bind (sum_each _ _); intro part8 part8_is
  apply WP.spec_bind (sum_each _ _); intro aAfter4 aAfter4_is
  apply WP.spec_bind (sum_each _ _); intro eAfter4 eAfter4_is
  apply WP.spec_bind (big_sigma_1_each _); intro part9 part9_is
  apply WP.spec_bind (sum_each _ _); intro part10 part10_is
  apply WP.spec_bind (choose_each _ _ _); intro part11 part11_is
  apply WP.spec_bind (round_constant_each 5#usize (by simp)); intro part12 part12_is
  apply WP.spec_bind (sum_each _ _); intro part13 part13_is
  apply WP.spec_bind (sum_each _ _); intro addedIn5 addedIn5_is
  apply WP.spec_bind (big_sigma_0_each _); intro part14 part14_is
  apply WP.spec_bind (majority_each _ _ _); intro part15 part15_is
  apply WP.spec_bind (sum_each _ _); intro onlyInA onlyInA_is
  apply WP.spec_bind (sum_each _ _); intro part16 part16_is
  apply WP.spec_bind (sum_each _ _); intro part17 part17_is
  simp only [WP.spec_ok]
  have at4 : ((4#usize).val) = 4 := by simp
  have at5 : ((5#usize).val) = 5 := by simp
  have a4 : Each aAfter4 fun lane => (afterRound4 head word4 lane).a := fun lane inside => by
    simp only [part_is lane inside, part1_is lane inside, part2_is lane inside, part3_is lane inside,
      part4_is lane inside, part5_is lane inside, addedIn4_is lane inside, part6_is lane inside,
      part7_is lane inside, part8_is lane inside, aAfter4_is lane inside,
      a_is lane inside, b_is lane inside, c_is lane inside, e_is lane inside, f_is lane inside, g_is lane inside,
      h_is lane inside, at4, afterRound4, headHash, constantAt, round, Arm.hashOf]
    ac_rfl
  have e4 : Each eAfter4 fun lane => (afterRound4 head word4 lane).e := fun lane inside => by
    simp only [part_is lane inside, part1_is lane inside, part2_is lane inside, part3_is lane inside,
      part4_is lane inside, part5_is lane inside, addedIn4_is lane inside, eAfter4_is lane inside,
      d_is lane inside, e_is lane inside, f_is lane inside, g_is lane inside,
      h_is lane inside, at4, afterRound4, headHash, constantAt, round, Arm.hashOf]
    ac_rfl
  refine ⟨rfl, a4, e4, fun lane inside word5 => ?_, fun lane inside word5 => ?_⟩
  · simp only [part9_is lane inside, part10_is lane inside, part11_is lane inside, part12_is lane inside,
      part13_is lane inside, addedIn5_is lane inside, part14_is lane inside, part15_is lane inside,
      onlyInA_is lane inside, part16_is lane inside,
      a4 lane inside, e4 lane inside, a_is lane inside, b_is lane inside, e_is lane inside, f_is lane inside,
      g_is lane inside, at5, constantAt]
    conv_rhs => rw [round]
    simp only [show (afterRound4 head word4 lane).b = (headHash head).a from rfl,
      show (afterRound4 head word4 lane).c = (headHash head).b from rfl,
      show (afterRound4 head word4 lane).f = (headHash head).e from rfl,
      show (afterRound4 head word4 lane).g = (headHash head).f from rfl,
      show (afterRound4 head word4 lane).h = (headHash head).g from rfl, headHash, Arm.hashOf]
    ac_rfl
  · simp only [part9_is lane inside, part10_is lane inside, part11_is lane inside, part12_is lane inside,
      part13_is lane inside, addedIn5_is lane inside, part17_is lane inside,
      e4 lane inside, c_is lane inside, e_is lane inside, f_is lane inside,
      g_is lane inside, at5, constantAt]
    conv_rhs => rw [round]
    simp only [show (afterRound4 head word4 lane).d = (headHash head).c from rfl,
      show (afterRound4 head word4 lane).f = (headHash head).e from rfl,
      show (afterRound4 head word4 lane).g = (headHash head).f from rfl,
      show (afterRound4 head word4 lane).h = (headHash head).g from rfl, headHash, Arm.hashOf]
    ac_rfl

/-- The variables after the round 7, from the words 4 to 7. -/
def afterRound7 (head : arm_hashes.Head) (word4 word5 word6 word7 : Arm.Register) (lane : Nat) : HashWords :=
  round (round (round (afterRound4 head word4 lane) (constantAt 5) (Arm.word word5 lane)) (constantAt 6)
    (Arm.word word6 lane)) (constantAt 7) (Arm.word word7 lane)

theorem rounds_4_to_7_spec (head : arm_hashes.Head) (group : arm_hashes.Group) (word4 word5 word6 word7 : Arm.Register)
    (good : GroupOf head word4 group) :
    arm_hashes.rounds_4_to_7 head group (Array.make 3#usize [word5, word6, word7]) ⦃ result =>
      ∃ abcds efghs, result = Array.make 2#usize [abcds, efghs] ∧ ∀ lane, lane < 4 →
        ∃ abcd efgh : Arm.Register, abcds.val[lane]? = some abcd ∧ efghs.val[lane]? = some efgh ∧
          Arm.hashOf abcd efgh = afterRound7 head word4 word5 word6 word7 lane ⦄ := by
  unfold arm_hashes.rounds_4_to_7
  simp only [read_place [word5, word6, word7] _ 0#usize word5 rfl, read_place [word5, word6, word7] _ 1#usize word6 rfl,
    read_place [word5, word6, word7] _ 2#usize word7 rfl, bind_ok]
  apply WP.spec_bind (words_apart_spec head.abcd)
  rintro _ ⟨a, b, c, d, rfl, a_is, b_is, _, _⟩
  simp only [read_place [a, b, c, d] _ 0#usize a rfl, read_place [a, b, c, d] _ 1#usize b rfl, bind_ok]
  apply WP.spec_bind (words_apart_spec head.efgh)
  rintro _ ⟨e, f, g, h, rfl, e_is, f_is, _, _⟩
  simp only [read_place [e, f, g, h] _ 0#usize e rfl, read_place [e, f, g, h] _ 1#usize f rfl, bind_ok]
  apply WP.spec_bind (sum_each _ _); intro a5 a5_is
  apply WP.spec_bind (sum_each _ _); intro e5 e5_is
  apply WP.spec_bind (round_constant_each 6#usize (by simp)); intro part part_is
  apply WP.spec_bind (sum_each _ _); intro part1 part1_is
  apply WP.spec_bind (sum_each _ _); intro part2 part2_is
  apply WP.spec_bind (choose_each _ _ _); intro part3 part3_is
  apply WP.spec_bind (big_sigma_1_each _); intro part4 part4_is
  apply WP.spec_bind (sum_each _ _); intro part5 part5_is
  apply WP.spec_bind (sum_each _ _); intro addedIn6 addedIn6_is
  apply WP.spec_bind (majority_each _ _ _); intro part6 part6_is
  apply WP.spec_bind (big_sigma_0_each _); intro part7 part7_is
  apply WP.spec_bind (sum_each _ _); intro part8 part8_is
  apply WP.spec_bind (sum_each _ _); intro a6 a6_is
  apply WP.spec_bind (sum_each _ _); intro e6 e6_is
  apply WP.spec_bind (round_constant_each 7#usize (by simp)); intro part9 part9_is
  apply WP.spec_bind (sum_each _ _); intro part10 part10_is
  apply WP.spec_bind (sum_each _ _); intro part11 part11_is
  apply WP.spec_bind (choose_each _ _ _); intro part12 part12_is
  apply WP.spec_bind (big_sigma_1_each _); intro part13 part13_is
  apply WP.spec_bind (sum_each _ _); intro part14 part14_is
  apply WP.spec_bind (sum_each _ _); intro addedIn7 addedIn7_is
  apply WP.spec_bind (majority_each _ _ _); intro part15 part15_is
  apply WP.spec_bind (big_sigma_0_each _); intro part16 part16_is
  apply WP.spec_bind (sum_each _ _); intro part17 part17_is
  apply WP.spec_bind (sum_each _ _); intro a7 a7_is
  apply WP.spec_bind (sum_each _ _); intro e7 e7_is
  apply WP.spec_bind (transposed_spec a7 a6 a5 group.a_after_4); intro abcds abcds_are
  apply WP.spec_bind (transposed_spec e7 e6 e5 group.e_after_4); intro efghs efghs_are
  simp only [WP.spec_ok]
  refine ⟨abcds, efghs, rfl, fun lane inside => ?_⟩
  obtain ⟨abcd, abcd_is, abcd_words⟩ := abcds_are lane inside
  obtain ⟨efgh, efgh_is, efgh_words⟩ := efghs_are lane inside
  refine ⟨abcd, efgh, abcd_is, efgh_is, ?_⟩
  have at6 : ((6#usize).val) = 6 := by simp
  have at7 : ((7#usize).val) = 7 := by simp
  have a5_word := (a5_is lane inside).trans (good.next_a lane inside (Arm.word word5 lane))
  have e5_word := (e5_is lane inside).trans (good.next_e lane inside (Arm.word word5 lane))
  have a4_word := good.a_is lane inside
  have e4_word := good.e_is lane inside
  have b_word : Arm.word b lane = (afterRound4 head word4 lane).c := b_is lane inside
  have a_word : Arm.word a lane = (afterRound4 head word4 lane).b := a_is lane inside
  have e_word : Arm.word e lane = (afterRound4 head word4 lane).f := e_is lane inside
  have f_word : Arm.word f lane = (afterRound4 head word4 lane).g := f_is lane inside
  dsimp only at a4_word e4_word
  rw [afterRound7]
  generalize afterRound4 head word4 lane = now4 at a5_word e5_word a4_word e4_word a_word b_word e_word f_word ⊢
  have a6_word : Arm.word a6 lane = (round (round now4 (constantAt 5) (Arm.word word5 lane)) (constantAt 6) (Arm.word word6 lane)).a := by
    simp only [part_is lane inside, part1_is lane inside, part2_is lane inside, part3_is lane inside,
      part4_is lane inside, part5_is lane inside, addedIn6_is lane inside, part6_is lane inside,
      part7_is lane inside, part8_is lane inside, a6_is lane inside, a5_word, e5_word, a4_word, e4_word, a_word,
      e_word, f_word, at6, constantAt, round]
    ac_rfl
  have e6_word : Arm.word e6 lane = (round (round now4 (constantAt 5) (Arm.word word5 lane)) (constantAt 6) (Arm.word word6 lane)).e := by
    simp only [part_is lane inside, part1_is lane inside, part2_is lane inside, part3_is lane inside,
      part4_is lane inside, part5_is lane inside, addedIn6_is lane inside, e6_is lane inside, e5_word, e4_word, b_word,
      e_word, f_word, at6, constantAt, round]
    ac_rfl
  have a7_word : Arm.word a7 lane = (round (round (round now4 (constantAt 5) (Arm.word word5 lane)) (constantAt 6)
      (Arm.word word6 lane)) (constantAt 7) (Arm.word word7 lane)).a := by
    simp only [part9_is lane inside, part10_is lane inside, part11_is lane inside, part12_is lane inside,
      part13_is lane inside, part14_is lane inside, addedIn7_is lane inside, part15_is lane inside,
      part16_is lane inside, part17_is lane inside, a7_is lane inside, a6_word, e6_word, a5_word, e5_word, a4_word, e4_word,
      e_word, at7]
    simp only [constantAt, round]
    ac_rfl
  have e7_word : Arm.word e7 lane = (round (round (round now4 (constantAt 5) (Arm.word word5 lane)) (constantAt 6)
      (Arm.word word6 lane)) (constantAt 7) (Arm.word word7 lane)).e := by
    simp only [part9_is lane inside, part10_is lane inside, part11_is lane inside, part12_is lane inside,
      part13_is lane inside, part14_is lane inside, addedIn7_is lane inside, e7_is lane inside, e6_word, e5_word, e4_word,
      a_word, e_word, at7]
    simp only [constantAt, round]
    ac_rfl
  simp only [Arm.words, List.cons.injEq, and_true] at abcd_words efgh_words
  obtain ⟨x0, x1, x2, x3⟩ := abcd_words
  obtain ⟨y0, y1, y2, y3⟩ := efgh_words
  rw [Arm.hashOf, x0, x1, x2, x3, y0, y1, y2, y3, a7_word, a6_word, a5_word, a4_word, e7_word, e6_word, e5_word, e4_word]
  rfl

/-! ## The rounds 8 to 63 -/

/-- The variables after the round 7 are those of the standard, for a block that holds these words. -/
theorem afterRound7_is (head : arm_hashes.Head) (start : HashWords) (first : List Nat) (good : HeadOf start first head)
    (word4 word5 word6 word7 : Arm.Register) (lane : Nat) (registers : Array Arm.Register 4#usize) (second : Arm.Register)
    (first_is : registers.val[0]? = some head.words) (second_is : registers.val[1]? = some second)
    (second_words : Arm.words second = [Arm.word word4 lane, Arm.word word5 lane, Arm.word word6 lane, Arm.word word7 lane]) :
    afterRound7 head word4 word5 word6 word7 lane = after start (registers.val.flatMap Arm.words) 8 := by
  obtain ⟨other, other_is, holds⟩ := holds_of_block registers 1 (by omega)
  rw [second_is] at other_is
  cases other_is
  have h0 := holds 0 (by omega)
  have h1 := holds 1 (by omega)
  have h2 := holds 2 (by omega)
  have h3 := holds 3 (by omega)
  simp only [Arm.words, List.cons.injEq, and_true] at second_words
  obtain ⟨s0, s1, s2, s3⟩ := second_words
  rw [s0] at h0
  rw [s1] at h1
  rw [s2] at h2
  rw [s3] at h3
  have four : headHash head = after start (registers.val.flatMap Arm.words) 4 :=
    good.rounds_are _ (block_length registers) (words_take registers _ first_is)
  rw [afterRound7, afterRound4, four, h0, h1, h2, h3]
  rfl

/-- A lane whose rounds 0 to 7 are done, on the block of this message. -/
def LoadedFrom8 (start : HashWords) (tail : List Nat) (lane : arm_hashes.Lane) : Prop :=
  (blockWords (paddedTail tail)).length = 16 ∧ Running start (blockWords (paddedTail tail)) 2 2 lane

theorem finish_four_spec (self : arm_hashes.Head) (start : HashWords) (first : List Nat) (good : HeadOf start first self)
    (group : arm_hashes.Group) (word4 word5 word6 word7 : Arm.Register) (group_good : GroupOf self word4 group)
    (words8 words12 : Array Arm.Register 4#usize) (tails : Nat → List Nat)
    (tails_are : ∀ (lane : Nat) (third fourth : Arm.Register), lane < 4 → words8.val[lane]? = some third →
      words12.val[lane]? = some fourth → Arm.words self.words
        ++ ([Arm.word word4 lane, Arm.word word5 lane, Arm.word word6 lane, Arm.word word7 lane]
          ++ (Arm.words third ++ Arm.words fourth)) = blockWords (paddedTail (tails lane))) :
    arm_hashes.Head.finish_four self group (Array.make 3#usize [word5, word6, word7]) words8 words12 ⦃ outputs =>
      ∀ place output, outputs.val[place]? = some output → registerBytes output = tailHash start (tails place) ⦄ := by
  unfold arm_hashes.Head.finish_four
  simp only [read_place [word5, word6, word7] _ 0#usize word5 rfl, read_place [word5, word6, word7] _ 1#usize word6 rfl,
    read_place [word5, word6, word7] _ 2#usize word7 rfl, bind_ok, group_good.word_is]
  apply WP.spec_bind (transposed_spec word4 word5 word6 word7)
  intro words4 words4_are
  apply WP.spec_bind (rounds_4_to_7_spec self group word4 word5 word6 word7 group_good)
  rintro _ ⟨abcds, efghs, rfl, rounds_are⟩
  simp only [read_place [abcds, efghs] _ 0#usize abcds rfl, read_place [abcds, efghs] _ 1#usize efghs rfl, bind_ok]
  apply WP.spec_bind (lane_after_spec self)
  intro empty _
  have four : arm_hashes.LANES.val = 4 := by simp [arm_hashes.LANES, arm_vectors.WORDS_PER_VECTOR]
  unfold arm_hashes.Head.finish_four_loop
  apply WP.spec_bind (every_place_giving (fun place _ lane => LoadedFrom8 start (tails place) lane)
    _ (fun lanes => (self, lanes)) _ ?turn ?stop)
  case turn =>
    intro current index before inside current_is _
    have low : index.val < 4 := by simpa using inside
    have below : index < arm_hashes.LANES := by scalar_tac
    obtain ⟨next, next_is, next_value⟩ := next_index index 4#usize inside
    obtain ⟨second, second_is, second_words⟩ := words4_are index.val low
    obtain ⟨abcd, efgh, abcd_is, efgh_is, hash_is⟩ := rounds_are index.val low
    have third_is := List.getElem?_eq_getElem (l := words8.val) (i := index.val) (by simpa using low)
    have fourth_is := List.getElem?_eq_getElem (l := words12.val) (i := index.val) (by simpa using low)
    set third := words8.val[index.val]'(by simpa using low)
    set fourth := words12.val[index.val]'(by simpa using low)
    have registers_first : (Array.make 4#usize [self.words, second, third, fourth]).val[0]? = some self.words := rfl
    have block_is : (Array.make 4#usize [self.words, second, third, fourth]).val.flatMap Arm.words
        = blockWords (paddedTail (tails index.val)) := by
      rw [← tails_are index.val third fourth low third_is fourth_is, ← second_words, Array.make_val]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have block_sixteen := block_length (Array.make 4#usize [self.words, second, third, fourth])
    have running : Running start (blockWords (paddedTail (tails index.val))) 2 0
        { abcd := abcd, efgh := efgh, words := Array.make 4#usize [self.words, second, third, fourth] } := by
      rw [← block_is]
      refine ⟨hash_is.trans (afterRound7_is self start first good _ _ _ _ _ _ second registers_first rfl second_words),
        fun group _ small => ?_⟩
      rw [Nat.mod_eq_of_lt (by omega)]
      exact holds_of_block _ group (by omega)
    rw [block_is] at block_sixteen
    obtain ⟨once, once_is, running1⟩ := value_of_spec (extend_words_spec 0#usize _ start _ block_sixteen 2 0 (by simp) (by omega) running)
    obtain ⟨twice, twice_is, running2⟩ := value_of_spec (extend_words_spec 1#usize _ start _ block_sixteen 2 1 (by simp) (by omega) running1)
    unfold arm_hashes.Head.finish_four_loop.body
    have written (lane : arm_hashes.Lane) : (Aeneas.Std.Array.set current index lane).val[index.val]? = some lane := by
      rw [Array.set_val_eq, List.getElem?_set_self (by simpa using low)]
    have rewritten (one two : arm_hashes.Lane) :
        ((Aeneas.Std.Array.set current index one).set index two) = Aeneas.Std.Array.set current index two := by
      apply Aeneas.Std.Array.ext
      simp only [Array.set_val_eq, List.set_set]
    simp only [below, ↓reduceIte, array_read _ _ _ abcd_is, array_read _ _ _ efgh_is, array_read _ _ _ second_is,
      array_read _ _ _ third_is, array_read _ _ _ fourth_is, array_write _ _ _ _ current_is, bind_ok,
      array_read_mut _ _ _ (written _), uncurry_apply_pair, once_is, rewritten, twice_is, next_is, WP.spec_ok]
    exact ⟨_, _, rfl, next_value, block_sixteen, running2⟩
  case stop =>
    intro current index past
    have not_below : ¬ index < arm_hashes.LANES := by scalar_tac
    unfold arm_hashes.Head.finish_four_loop.body
    simp only [not_below, ↓reduceIte, WP.spec_ok]
  rintro _ ⟨lanes, rfl, lanes_are⟩
  simp only [uncurry_apply_pair]
  have ready (place : Nat) (lane : arm_hashes.Lane) (lane_is : lanes.val[place]? = some lane) :
      LoadedFrom8 start (tails place) lane := by
    have inside : place < (4#usize).val := by simpa using (List.getElem?_eq_some_iff.mp lane_is).1
    obtain ⟨other, other_is, loaded⟩ := lanes_are place empty (by
      rw [Array.repeat_val]; exact List.getElem?_replicate_of_lt inside)
    rw [lane_is] at other_is
    cases other_is
    exact loaded
  apply WP.spec_mono (finish_from_round_8_spec self.start lanes start good.start_is
    (fun place => blockWords (paddedTail (tails place)))
    (fun place inside => (ready place _ (List.getElem?_eq_getElem (by simpa using inside))).1)
    (fun place lane lane_is => (ready place lane lane_is).2))
  intro outputs outputs_are place output output_is
  rw [bytes_of_hashed _ _ _ (outputs_are place output output_is), tailHash]

/-! ## Four values at once -/

/-- The sixteen bytes of a register, by halves of its words. -/
theorem registerBytes_halves (register : Arm.Register) :
    registerBytes register = bigEndian 2 (highHalf (Arm.word register 0)).toNat ++ bigEndian 2 (lowHalf (Arm.word register 0)).toNat
      ++ (bigEndian 2 (highHalf (Arm.word register 1)).toNat ++ bigEndian 2 (lowHalf (Arm.word register 1)).toNat)
      ++ (bigEndian 2 (highHalf (Arm.word register 2)).toNat ++ bigEndian 2 (lowHalf (Arm.word register 2)).toNat)
      ++ (bigEndian 2 (highHalf (Arm.word register 3)).toNat ++ bigEndian 2 (lowHalf (Arm.word register 3)).toNat) := by
  simp only [registerBytes, Arm.words, wordBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil, bytes_of_halves,
    List.append_assoc]

theorem registerBytes_length (register : Arm.Register) : (registerBytes register).length = 16 := by
  simp [registerBytes, wordBytes, Arm.words, bigEndian_length]

theorem transposed_word {v0 v1 v2 v3 turned : Arm.Register} {place : Nat} (value : Nat → Arm.Register)
    (values_are : value 0 = v0 ∧ value 1 = v1 ∧ value 2 = v2 ∧ value 3 = v3)
    (words_are : Arm.words turned = [Arm.word v0 place, Arm.word v1 place, Arm.word v2 place, Arm.word v3 place])
    (lane : Nat) (low : lane < 4) : Arm.word turned lane = Arm.word (value lane) place := by
  obtain ⟨rfl, rfl, rfl, rfl⟩ := values_are
  simp only [Arm.words, List.cons.injEq, and_true] at words_are
  obtain ⟨w0, w1, w2, w3⟩ := words_are
  rcases (by omega : lane = 0 ∨ lane = 1 ∨ lane = 2 ∨ lane = 3) with rfl | rfl | rfl | rfl <;> assumption

/-- The high half of a word that starts the padding, in every place. -/
theorem padding_word_spec : arm_vectors.PADDING_START <<< 16#i32 ⦃ (word : Std.U32) => word.bv = 0x80000000#32 ⦄ := by
  have shifted : arm_vectors.PADDING_START <<< 16#i32 = ok ⟨arm_vectors.PADDING_START.bv <<< 16⟩ := rfl
  rw [shifted, WP.spec_ok]
  simp [arm_vectors.PADDING_START]

/-- **`F` on four values at once.** -/
theorem hash_four_values_spec (self : arm_hashes.Head) (start : HashWords) (first : List Nat)
    (good : HeadOf start first self) (first_length : first.length = 16) (group : arm_hashes.Group)
    (word4 indexWords : Arm.Register) (group_good : GroupOf self word4 group) (values : Array Arm.Register 4#usize)
    (tails : Nat → List Nat)
    (tails_are : ∀ (lane : Nat) (value : Arm.Register), lane < 4 → values.val[lane]? = some value → tails lane
      = first ++ (bigEndian 4 (Arm.word word4 lane).toNat ++ bigEndian 2 (highHalf (Arm.word indexWords lane)).toNat)
          ++ registerBytes value) :
    arm_hashes.Head.hash_four_values self group indexWords values ⦃ outputs =>
      ∀ place output, outputs.val[place]? = some output → registerBytes output = tailHash start (tails place) ⦄ := by
  have hash_bytes : params.HASH_SIZE_BYTES.val = 16 := hash_size
  have address_bytes : params.ADDRESS_SIZE_BYTES.val = 22 := address_size
  obtain ⟨v0, v1, v2, v3, rfl⟩ := four_elements values
  let value (lane : Nat) : Arm.Register := [v0, v1, v2, v3].getD lane 0
  unfold arm_hashes.Head.hash_four_values
  apply WP.spec_bind (transposed_spec v0 v1 v2 v3)
  intro turned turned_are
  obtain ⟨t0, t0_is, t0_words⟩ := turned_are 0 (by omega)
  obtain ⟨t1, t1_is, t1_words⟩ := turned_are 1 (by omega)
  obtain ⟨t2, t2_is, t2_words⟩ := turned_are 2 (by omega)
  obtain ⟨t3, t3_is, t3_words⟩ := turned_are 3 (by omega)
  simp only [array_read turned 0#usize t0 t0_is, array_read turned 1#usize t1 t1_is, array_read turned 2#usize t2 t2_is,
    array_read turned 3#usize t3 t3_is, bind_ok]
  apply WP.spec_bind (with_high_halves_each indexWords t0); intro word5 word5_is
  apply WP.spec_bind (straddling_each t0 t1); intro word6 word6_is
  apply WP.spec_bind (straddling_each t1 t2); intro word7 word7_is
  apply WP.spec_bind (straddling_each t2 t3); intro word8 word8_is
  apply WP.spec_bind padding_word_spec; intro paddingWord paddingWord_is
  apply WP.spec_bind (repeated_each paddingWord); intro padding padding_is
  apply WP.spec_bind (straddling_each t3 padding); intro word9 word9_is
  apply WP.spec_bind zero_each; intro none none_is
  apply WP.spec_bind (transposed_spec word8 word9 none none); intro words8 words8_are
  step as ⟨ tail, tail_is ⟩
  have tail_value : tail.val = 38 := by omega
  apply WP.spec_bind (length_words_spec tail (by omega)); intro words12 words12_are
  apply finish_four_spec self start first good group word4 word5 word6 word7 group_good words8 _ tails
  intro lane third fourth low third_is fourth_is
  obtain ⟨other, other_is, third_words⟩ := words8_are lane low
  rw [third_is] at other_is
  cases other_is
  have fourth_same : fourth = words12 := by
    rw [Array.repeat_val, List.getElem?_replicate_of_lt (by simpa using low)] at fourth_is
    exact (Option.some.inj fourth_is).symm
  have value_is : (Array.make 4#usize [v0, v1, v2, v3]).val[lane]? = some (value lane) := by
    rw [Array.make_val]
    rcases (by omega : lane = 0 ∨ lane = 1 ∨ lane = 2 ∨ lane = 3) with rfl | rfl | rfl | rfl <;> rfl
  have turn {turned : Arm.Register} {place : Nat} := transposed_word (turned := turned) (place := place) value ⟨rfl, rfl, rfl, rfl⟩
  rw [tail_value] at words12_are
  refine (words_of_wordBytes _ rfl).symm.trans (congrArg blockWords ?_)
  have first_bytes : wordBytes (Arm.words self.words) = first := good.words_are
  rw [tails_are lane (value lane) low value_is, value_block first _ _ first_length (by simp [bigEndian_length])
    (registerBytes_length _), third_words, fourth_same, words12_are, wordBytes_append, first_bytes, word5_is lane low,
    word6_is lane low, word7_is lane low, word8_is lane low, word9_is lane low, none_is lane low]
  beta_reduce
  rw [padding_is lane low]
  beta_reduce
  rw [paddingWord_is, turn t0_words lane low, turn t1_words lane low, turn t2_words lane low,
    turn t3_words lane low, registerBytes_halves]
  simp only [List.cons_append, List.nil_append, wordBytes_cons, bytes_of_joined, bigEndian_two]
  congr 1

end ShrincsProofs.Rust.ArmGroups
