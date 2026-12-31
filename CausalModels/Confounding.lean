/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import CausalModels.Basic
public import CausalModels.Identifiability
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# Observation does not identify effects

Three models of two binary variables `X` (`false`) and `Y` (`true`): `X` causes `Y`, `Y` causes `X`,
or both depend on the same exogenous bit. All three have the same joint distribution of `X` and `Y`,
but setting `X` has different effects. So no function of the joint distribution gives the effect
(`not_identifies_outcomeUnderSetX`), and in the third model observing `X` and setting `X` lead to
different probabilities of `Y` (`conditioning_disagrees_with_intervention`).
-/

@[expose] public section

namespace CausalModels.Confounding

open Model
open scoped ENNReal NNReal

variable {U : Type*}

/-- Two binary variables: `root`, which depends only on the context, and the other one, which may
also depend on `root`. -/
def binary (root : Bool) (rootEq : U → Bool) (childEq : U → Bool → Bool) :
    Model Bool U Bool where
  graph := ⟨fun p v => p = root ∧ v ≠ root⟩
  acyclic := Subrelation.wf (r := fun p v : Bool =>
      (if p = root then 0 else 1) < (if v = root then 0 else 1))
    (fun ⟨hp, hv⟩ => by simp [hp, hv]) (measure (fun p : Bool => if p = root then 0 else 1)).wf
  equation := fun v u parents =>
    if h : v = root then rootEq u else childEq u (parents ⟨root, rfl, h⟩)

/-- The value of the root after an intervention: the value that it is set to, or else that of its
equation. -/
theorem binary_root (root : Bool) (f : U → Bool) (g : U → Bool → Bool)
    (u : U) (s : Setting Bool Bool) :
    (binary root f g).response u s root = (s root).getD (f u) := by
  cases h : s root with
  | none => simpa [binary, h] using (binary root f g).response_unforced u h
  | some b => simpa [h] using (binary root f g).response_forced u h

/-- The value of the child after an intervention: the value that it is set to, or else that of its
equation at the new value of the root. -/
theorem binary_child (root child : Bool) (ne : child ≠ root)
    (f : U → Bool) (g : U → Bool → Bool) (u : U) (s : Setting Bool Bool) :
    (binary root f g).response u s child = (s child).getD (g u ((s root).getD (f u))) := by
  cases h : s child with
  | none =>
    rw [(binary root f g).response_unforced u h]
    simp [binary, ne, ← binary_root root f g u s]
  | some b => simpa [h] using (binary root f g).response_forced u h

/-! ### Three mechanisms -/

/-- A fair bit, and a number out of four. -/
abbrev Context := Bool × Fin 4

/-- The rational number `numerator / denominator` as a probability. -/
noncomputable def fraction (numerator denominator : ℕ) : ℝ≥0∞ :=
  ((numerator : ℝ≥0) / (denominator : ℝ≥0) : ℝ≥0)

/-- All eight contexts are equally likely. -/
noncomputable def contextLaw : PMF Context :=
  PMF.ofFintype (fun _ => fraction 1 8) (by
    rw [Finset.sum_const, Finset.card_univ, show Fintype.card Context = 8 by decide]
    rw [fraction, nsmul_eq_mul, ← ENNReal.coe_natCast, ← ENNReal.coe_mul, ← ENNReal.coe_one]
    congr 1
    norm_num)

/-- The two parts of a context are independent. -/
theorem independent_coordinates (b : Bool) (n : Fin 4) :
    contextLaw (b, n) =
      (contextLaw.map Prod.fst) b * (contextLaw.map Prod.snd) n := by
  classical
  cases b <;> fin_cases n <;>
    simp only [contextLaw, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Fintype.sum_bool,
      Fin.sum_univ_succ, PMF.ofFintype_apply]
  all_goals
    simp
    simp only [fraction, ← ENNReal.coe_add, ← ENNReal.coe_mul, ENNReal.coe_inj]
    norm_num

/-- An event of probability 1/4. -/
def disturbance (u : Context) : Bool := u.2 == 0

/-- `X` causes `Y`, which is `X` except under a disturbance. -/
def forward : Model Bool Context Bool :=
  binary false Prod.fst (fun u x => x.xor (disturbance u))

/-- `Y` causes `X`, which is `Y` except under a disturbance. -/
def reverse : Model Bool Context Bool :=
  binary true Prod.fst (fun u y => y.xor (disturbance u))

/-- Neither causes the other: both are computed from the same bit of the context. -/
def confounded : Model Bool Context Bool where
  graph := ⟨fun _ _ => False⟩
  acyclic := ⟨fun v => Acc.intro v (fun _ h => h.elim)⟩
  equation := fun v u _ => if v then u.1.xor (disturbance u) else u.1

/-- The values of `X` and `Y`. -/
def observe (values : Bool → Bool) : Bool × Bool := (values false, values true)

private theorem forward_response (u : Context) (s : Setting Bool Bool) :
    observe (forward.response u s) =
      ((s false).getD u.1, (s true).getD (((s false).getD u.1).xor (disturbance u))) := by
  simp [observe, forward, binary_root, binary_child]

private theorem reverse_response (u : Context) (s : Setting Bool Bool) :
    observe (reverse.response u s) =
      ((s false).getD (((s true).getD u.1).xor (disturbance u)), (s true).getD u.1) := by
  simp [observe, reverse, binary_root, binary_child]

private theorem confounded_response (u : Context) (s : Setting Bool Bool) :
    observe (confounded.response u s) =
      ((s false).getD u.1, (s true).getD (u.1.xor (disturbance u))) := by
  change ((confounded.intervene s).solve u false, (confounded.intervene s).solve u true) = _
  rw [(confounded.intervene s).solution_solve u false,
    (confounded.intervene s).solution_solve u true]
  rfl

/-- The joint distribution of `X` and `Y` without intervention. -/
noncomputable def observational (m : Model Bool Context Bool) : PMF (Bool × Bool) :=
  m.responseLaw (fun _ => none) contextLaw observe

/-- In the model in which `X` causes `Y` each pair of equal values has the probability 3/8 and each
pair of different values 1/8. -/
theorem forward_observational (x y : Bool) :
    observational forward (x, y) = if x = y then fraction 3 8 else fraction 1 8 := by
  classical
  cases x <;> cases y <;>
    simp only [observational, Model.responseLaw, PMF.map_apply, forward_response, disturbance,
      contextLaw, tsum_fintype, Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_succ,
      PMF.ofFintype_apply] <;> simp
  all_goals
    simp only [fraction, ← ENNReal.coe_add, ENNReal.coe_inj]
    norm_num

/-- The three mechanisms have the same joint distribution. -/
theorem same_observational :
    observational forward = observational reverse ∧
    observational forward = observational confounded := by
  classical
  constructor
  · ext ⟨x, y⟩
    rw [forward_observational]
    cases x <;> cases y <;>
      simp only [observational, Model.responseLaw, PMF.map_apply, reverse_response, disturbance,
        contextLaw, tsum_fintype, Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_succ,
        PMF.ofFintype_apply] <;> simp
    all_goals
      simp only [fraction, ← ENNReal.coe_add, ENNReal.coe_inj]
      norm_num
  · apply PMF.ext
    intro xy
    simp only [observational, Model.responseLaw, PMF.map_apply, forward_response,
      confounded_response, Option.getD_none]

/-- The distribution of `Y` after setting `X` to true. -/
noncomputable def outcomeUnderSetX (m : Model Bool Context Bool) : PMF Bool :=
  m.responseLaw (.single false true) contextLaw (fun values => (observe values).2)

/-- They differ in the probability of `Y` after setting `X` to true. -/
theorem intervention_masses :
    outcomeUnderSetX forward true = fraction 3 4 ∧
      outcomeUnderSetX reverse true = fraction 1 2 ∧
      outcomeUnderSetX confounded true = fraction 1 2 := by
  classical
  simp only [outcomeUnderSetX, Model.responseLaw, PMF.map_apply, forward_response, reverse_response,
    confounded_response, Setting.single, disturbance, contextLaw, tsum_fintype,
    Fintype.sum_prod_type,
    Fintype.sum_bool, Fin.sum_univ_succ, PMF.ofFintype_apply]
  simp
  simp only [fraction, ← ENNReal.coe_add, ENNReal.coe_inj]
  norm_num

/-- The conditional probability of `Y` given that `X` is observed to be true. -/
noncomputable def observedYGivenX (m : Model Bool Context Bool) : ℝ≥0∞ :=
  observational m (true, true) /
    (observational m (true, false) + observational m (true, true))

/-- If `X` causes `Y`, then `Y` is true with probability 3/4 given that `X` is observed to be
true. -/
theorem observed_forward_mass : observedYGivenX forward = fraction 3 4 := by
  rw [observedYGivenX, forward_observational, forward_observational]
  simp only [Bool.true_eq_false, ite_false, ite_true, fraction, Nat.cast_ofNat, Nat.cast_one]
  rw [← ENNReal.coe_add, ← ENNReal.coe_div (by norm_num : (1 / 8 + 3 / 8 : ℝ≥0) ≠ 0)]
  rw [ENNReal.coe_inj]
  norm_num

/-- Under confounding, observing `X` and setting `X` give different probabilities of `Y`. -/
theorem conditioning_disagrees_with_intervention :
    observedYGivenX confounded = fraction 3 4 ∧
      outcomeUnderSetX confounded true ≠ observedYGivenX confounded := by
  have observed : observedYGivenX confounded = fraction 3 4 := by
    simpa only [observedYGivenX, ← same_observational.2] using observed_forward_mass
  refine ⟨observed, ?_⟩
  rw [observed, intervention_masses.2.2]
  simp only [fraction, Nat.cast_ofNat, Nat.cast_one, ne_eq, ENNReal.coe_inj]
  norm_num

/-- The joint distribution of `X` and `Y` does not identify the effect of setting `X` on `Y`. -/
theorem not_identifies_outcomeUnderSetX :
    ¬ Identifies observational fun m => outcomeUnderSetX m true := by
  intro h
  have eq := h forward reverse same_observational.1
  simp only [intervention_masses.1, intervention_masses.2.1, fraction, Nat.cast_ofNat,
    Nat.cast_one, ENNReal.coe_inj] at eq
  norm_num at eq

end CausalModels.Confounding
