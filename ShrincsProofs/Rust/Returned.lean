/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org

What is known of a program that has returned. Other files prove that each function of the crate returns. Here that is
given, and the program is walked from its answer: what a step would need in order not to panic is no longer asked.
-/
import ShrincsProofs.Rust.Extracted.Crate

open Aeneas Aeneas.Std Result
open Lean.Order

namespace ShrincsProofs.Rust.Returned

/-- A program that returned keeps what was proved of it. -/
theorem kept {α : Type} {program : Result α} {promise : α → Prop} {answer : α} (promised : program ⦃ promise ⦄)
    (returned : program = ok answer) : promise answer := by
  rwa [returned, WP.spec_ok] at promised

/-- What is proved of a program may be joined to the fact that it returned. -/
theorem with_its_answer {α : Type} {program : Result α} {promise : α → Prop} (promised : program ⦃ promise ⦄) :
    program ⦃ fun answer => promise answer ∧ program = ok answer ⦄ := by
  cases program using Result.cases with
  | ret value => simpa using promised
  | vis effect rest => simp at promised
  | div => simp at promised

/-- A program of two parts that returned: the first part returned, then the second. -/
theorem first_part {α β : Type} {first : Result α} {next : α → Result β} {answer : β}
    (returned : Std.bind first next = ok answer) : ∃ value, first = ok value ∧ next value = ok answer := by
  cases first using Result.cases with
  | ret value => exact ⟨value, rfl, by simpa using returned⟩
  | vis effect rest =>
    have impossible : (Std.bind (Result.vis effect rest) next) ⦃ fun _ => True ⦄ := by
      rw [returned, WP.spec_ok]
      trivial
    simp at impossible
  | div =>
    have impossible : (Std.bind (Result.div : Result α) next) ⦃ fun _ => True ⦄ := by
      rw [returned, WP.spec_ok]
      trivial
    simp at impossible

unseal Result in
/-- A loop is the limit of its first turns: one of them already gives its answer. -/
theorem answer_of_a_chain {α : Type} {walks : Result α → Prop} (is_chain : chain walks) {answer : α}
    (ends : CCPO.csup is_chain = ok answer) : walks (ok answer) :=
  Data.Coinductive.ITree.csup_ret_mem is_chain ends

/-- A loop that returned: what each turn keeps, and what the last one gives. -/
theorem loop_kept {α β : Type} {body : α → Result (ControlFlow α β)} (invariant : α → Prop) (promise : β → Prop)
    (turn : ∀ current next, invariant current → body current = ok next →
      match next with
      | ControlFlow.cont following => invariant following
      | ControlFlow.done last => promise last)
    {first : α} {answer : β} (holds : invariant first) (returned : loop body first = ok answer) : promise answer := by
  have every : ∀ current, invariant current → ∀ last, loop body current = ok last → promise last := by
    refine loop.fixpoint_induct body
      (fun walk => ∀ current, invariant current → ∀ last, walk current = ok last → promise last) ?_ ?_
    · refine admissible_pi_apply
        (fun current (walked : Result β) => invariant current → ∀ last, walked = ok last → promise last) ?_
      intro current walks is_chain each current_holds last ends
      exact each _ (answer_of_a_chain is_chain ends) current_holds last rfl
    · intro walk each current current_holds last ends
      obtain ⟨next, next_is, ends⟩ := first_part ends
      have kept_here := turn current next current_holds next_is
      cases next with
      | cont following => exact each following kept_here last ends
      | done last_value =>
        rw [Result.ok.injEq] at ends
        rwa [← ends]
  exact every first holds answer returned

end ShrincsProofs.Rust.Returned
