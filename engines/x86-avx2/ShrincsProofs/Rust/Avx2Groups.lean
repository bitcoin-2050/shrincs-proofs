/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

Blocks that begin with the same five words, eight at once: what `src/avx2_hashes.rs` keeps of their first rounds, as
Aeneas translated it.
-/
import ShrincsProofs.Rust.Avx2Rounds

open Aeneas Aeneas.Std Result
open ShrincsProofs.Spec.Sha256 ShrincsProofs.Spec.Instructions ShrincsProofs.Rust.RoundsByNumber
open ShrincsProofs.Rust.Avx2Vectors ShrincsProofs.Rust.Avx2Rounds ShrincsProofs.Rust.Chunks

namespace ShrincsProofs.Rust.Avx2Groups

open bitcoin2050_shrincs

/-- What a group keeps, for any blocks that begin with its five words: the states after five rounds, `W_4`, and the two
terms of `W_16` to `W_19` that only need these words. -/
structure GroupOf (start : Nat → HashWords) (block : Nat → List Word) (group : avx2_hashes.Group) : Prop where
  start_is : ∀ place, place < 8 → stateAt group.start.state place = start place
  after_five : AfterRounds start block 5 group.after_round_4
  word_4 : Scheduled block 4 group.word_4
  parts : ∀ t, t < 4 → Each (registerAt group.parts_of_words_16_to_19 t)
    fun place => wordAt (block place) t + smallSigma0 (wordAt (block place) (t + 1))

set_option maxRecDepth 4000 in
theorem group_new_spec (start : Nat → HashWords) (from_ : avx2_hashes.Start) (head : Array Avx2.Register 5#usize)
    (start_is : ∀ place, place < 8 → stateAt from_.state place = start place) :
    avx2_hashes.Group.new from_ head ⦃ group => ∀ block : Nat → List Word,
      (∀ t, t < 5 → Scheduled block t (registerAt head t)) → GroupOf start block group ⦄ := by
  have whole (block : Nat → List Word) (heads : ∀ t, t < 5 → Scheduled block t (registerAt head t)) :
      avx2_hashes.Group.new from_ head ⦃ group => GroupOf start block group ⦄ := by
    have done := no_round (start := start) (block := block) from_.state start_is
    unfold avx2_hashes.Group.new
    refine one_round done (heads 0 (by omega)) (by decide) (by scalar_tac) (by omega) ?_; clear done; intro state done
    refine one_round done (heads 1 (by omega)) (by decide) (by scalar_tac) (by omega) ?_; clear done; intro state done
    refine one_round done (heads 2 (by omega)) (by decide) (by scalar_tac) (by omega) ?_; clear done; intro state done
    refine one_round done (heads 3 (by omega)) (by decide) (by scalar_tac) (by omega) ?_; clear done; intro state done
    refine one_round done (heads 4 (by omega)) (by decide) (by scalar_tac) (by omega) ?_; clear done; intro state done
    have part (t : Nat) (inside : t < 4) (mixed both : Avx2.Register)
        (mixed_is : Each mixed fun place => smallSigma0 (Avx2.dword (registerAt head (t + 1)) place))
        (both_is : Each both fun place => Avx2.dword (registerAt head t) place + Avx2.dword mixed place) :
        Each both fun place => wordAt (block place) t + smallSigma0 (wordAt (block place) (t + 1)) := by
      intro place small
      refine (both_is place small).trans ?_
      dsimp only
      rw [mixed_is place small, heads t (by omega) place small]
      dsimp only
      rw [heads (t + 1) (by omega) place small]
    apply WP.spec_bind (small_sigma_0_each _); intro m0 m0_is
    apply WP.spec_bind (sum_each _ _); intro p0 p0_is
    apply WP.spec_bind (small_sigma_0_each _); intro m1 m1_is
    apply WP.spec_bind (sum_each _ _); intro p1 p1_is
    apply WP.spec_bind (small_sigma_0_each _); intro m2 m2_is
    apply WP.spec_bind (sum_each _ _); intro p2 p2_is
    apply WP.spec_bind (small_sigma_0_each _); intro m3 m3_is
    apply WP.spec_bind (sum_each _ _); intro p3 p3_is
    simp only [WP.spec_ok]
    refine ⟨start_is, done, heads 4 (by omega), fun t inside => ?_⟩
    rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3) with rfl | rfl | rfl | rfl
    · exact part 0 (by omega) m0 p0 m0_is p0_is
    · exact part 1 (by omega) m1 p1 m1_is p1_is
    · exact part 2 (by omega) m2 p2 m2_is p2_is
    · exact part 3 (by omega) m3 p3 m3_is p3_is
  obtain ⟨group, group_is, _⟩ := Copies.value_of_spec
    (whole (fun place => wordsAt head.val place) fun t inside place small => by
    have there : t < head.val.length := by simpa using inside
    dsimp only
    rw [wordAt_first _ t (by simpa [wordsAt] using inside), registerAt, wordsAt, List.getD_eq_getElem?_getD,
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem there]
    rfl)
  rw [group_is, WP.spec_ok]
  intro block heads
  have known := whole block heads
  rwa [group_is, WP.spec_ok] at known

end ShrincsProofs.Rust.Avx2Groups
