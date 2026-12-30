/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import CausalModels

/-! Worked examples. -/

open scoped ENNReal

namespace CausalModelsTest

open CausalModels

/-- The number `n` is the parent of `n + 1`, which adds one to it. Variable `0` is the context. -/
def chain : Model ℕ ℕ ℕ where
  graph := ⟨fun p v => p + 1 = v⟩
  acyclic := Subrelation.wf (fun h => h ▸ Nat.lt_succ_self _) Nat.lt_wfRel.wf
  equation
    | 0, u, _ => u
    | v + 1, _, parents => parents ⟨v, rfl⟩ + 1

/-- A model with infinitely many variables has solutions too. -/
example (u n : ℕ) : chain.solve u n = u + n := by
  induction n with
  | zero => exact chain.solution_solve u 0
  | succ n ih => rw [chain.solution_solve u (n + 1)]; exact congrArg (· + 1) ih

/-- Setting variable 3 leaves variable 2 alone. -/
example (u a : ℕ) : chain.response u (.single 3 a) 2 = chain.solve u 2 := by
  refine chain.response_eq_of_unaffected u fun p hp => ite_eq_right ?_
  have : p ≤ 2 := by
    induction hp using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | head h _ ih => exact (Nat.le_of_lt (h ▸ Nat.lt_succ_self _)).trans ih
  omega

/-- No function of the joint distribution recovers the effect of an intervention. -/
example : ¬ ∃ recover : PMF (Bool × Bool) → ℝ≥0∞, ∀ m, recover (Confounding.observational m) =
    Confounding.outcomeUnderSetX m true := fun h =>
  Confounding.not_identifies_outcomeUnderSetX ((total_factor_iff _ _).mp h).1

end CausalModelsTest
