/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import CausalModels
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Instances

/-! Do the definitions mean what they should? Positive and negative instances, and the values of
the functions at small arguments. -/

open scoped ENNReal

namespace CausalModelsTest.Sanity

open CausalModels

/-! ### Models, solutions and interventions -/

/-- A chain `0 → 1 → 2` of numbers: variable `0` is the context, `1` doubles it, and `2` adds the
context to variable `1`. -/
def line : Model (Fin 3) ℕ ℕ where
  graph := ⟨fun p v => p.val + 1 = v.val⟩
  acyclic := Subrelation.wf (fun {p v} (h : p.val + 1 = v.val) => show p.val < v.val by omega)
    (measure Fin.val).wf
  equation
    | 0, u, _ => u
    | 1, _, parents => 2 * parents ⟨0, rfl⟩
    | 2, u, parents => parents ⟨1, rfl⟩ + u

/-- The values `5, 10, 15` satisfy all equations in the context `5`. -/
example : line.Solution 5 ![5, 10, 15] := by
  intro v; fin_cases v <;> rfl

/-- One wrong value is enough for not being a solution, and so is another context. -/
example : ¬ line.Solution 5 ![5, 10, 16] ∧ ¬ line.Solution 4 ![5, 10, 15] :=
  ⟨fun h => absurd (h 2) (by decide), fun h => absurd (h 0) (by decide)⟩

/-- `solve` finds the solution. -/
example : line.solve 5 = ![5, 10, 15] :=
  (Model.Solution.eq_solve (by intro v; fin_cases v <;> rfl)).symm

/-- `single` sets one variable and no other. -/
example : (Setting.single 1 7 : Setting (Fin 3) ℕ) = ![none, some 7, none] := by decide

/- After setting the middle of the chain, what comes before it keeps its value and what comes after
it is calculated from the new value. -/
#guard List.ofFn (line.response 5 (.single 1 7)) = [5, 7, 12]
/- Setting the first variable changes all later ones, but not the context, which variable `2`
uses too. -/
#guard List.ofFn (line.response 5 (.single 0 1)) = [1, 2, 7]
/- Two variables set at once. -/
#guard List.ofFn (line.response 5 ![some 1, none, some 0]) = [1, 2, 0]
/- Of two interventions in a row the later one has priority. The other order gives another result.
-/
#guard List.ofFn (((line.intervene (.single 1 7)).intervene (.single 1 8)).solve 5) = [5, 8, 13]
#guard List.ofFn (((line.intervene (.single 1 8)).intervene (.single 1 7)).solve 5) = [5, 7, 12]

/-- An intervention keeps the graph. -/
example : (line.intervene (.single 1 7)).graph.Adj 0 1 := rfl

/-- The distribution of the last variable after an intervention on the middle one, for any
distribution of the context: seven more than the context. Without the intervention it would be three
times the context. -/
example (law : PMF ℕ) : line.responseLaw (.single 1 7) law (· 2) = law.map (7 + ·) := by
  refine congrArg (PMF.map · _) (funext fun u => ?_)
  refine (line.response_unforced u (v := 2) rfl).trans ?_
  exact congrArg (· + u) (line.response_forced u (v := 1) rfl)

/-! ### Identifiability

The models are the numbers `0, 1, 2, 3`. One observes whether a number is at least `2`. -/

/-- What is observed. -/
def large (m : Fin 4) : Bool := 2 ≤ m.val

/-- The observation identifies itself and every constant, but not the parity. -/
example : Identifies large (fun m => !large m) ∧ Identifies large (fun _ => 0) ∧
    ¬ Identifies large fun m => m.val % 2 := by
  refine ⟨fun _ _ h => congrArg _ h, fun _ _ _ => rfl, fun h => ?_⟩
  exact absurd (h 0 1 rfl) (by decide)

/-- The parities that are left open after the observation `true`: both. -/
example : identifiedSet large (fun m => m.val % 2) true = {0, 1} := by
  ext t
  constructor
  · rintro ⟨m, -, rfl⟩
    exact Nat.mod_two_eq_zero_or_one m.val
  · rintro (rfl | rfl)
    exacts [⟨2, rfl, rfl⟩, ⟨3, rfl, rfl⟩]

/-- The numbers that are left open after the observation `true`: `2` and `3`, not `0` and `1`. -/
example : identifiedSet large id true = {2, 3} := by
  ext t
  constructor
  · rintro ⟨m, hm, rfl⟩
    revert hm
    exact (by decide : ∀ m : Fin 4, large m = true → m = 2 ∨ m = 3) m
  · rintro (rfl | rfl)
    exacts [⟨2, rfl, rfl⟩, ⟨3, rfl, rfl⟩]

/-- The observation `7` is made in no model, so no value is left open. -/
example : identifiedSet (fun m : Fin 4 => m.val) id 7 = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨m, (hm : m.val = 7), _⟩ => absurd m.isLt (by omega)

/-- Without the model `3` the parity is identified after the observation `true`: only `0` is left
open. So the identified set can shrink properly. -/
example : identifiedSet (fun m : ({3}ᶜ : Set (Fin 4)) => large m.val) (fun m => m.val.val % 2) true
    = {0} := by
  ext t
  constructor
  · rintro ⟨⟨m, hm⟩, ho, rfl⟩
    exact (by decide : ∀ m : Fin 4, m ≠ 3 → large m = true → m.val % 2 = 0) m hm ho
  · rintro rfl
    exact ⟨⟨2, by decide⟩, rfl, rfl⟩

/-- An identified target: `10` for the large numbers and `0` for the small ones. -/
def tens (m : Fin 4) : ℕ := if large m then 10 else 0

theorem identifies_tens : Identifies large tens := by unfold Identifies; decide

/-- As a function of the classes of models that look alike, it has the same value at `2` and `3`,
which are one class. -/
example : quotientFactor large tens identifies_tens (Quotient.mk _ 3) = 10 ∧
    quotientFactor large tens identifies_tens (Quotient.mk _ 1) = 0 ∧
    (Quotient.mk _ 2 : Quotient (Setoid.ker large)) = Quotient.mk _ 3 :=
  ⟨rfl, rfl, Quotient.sound rfl⟩

/-- As a function of the observations it has the value `10` at `true` and `0` at `false`. -/
example : rangeFactor large tens identifies_tens ⟨true, 3, rfl⟩ = 10 ∧
    rangeFactor large tens identifies_tens ⟨false, 0, rfl⟩ = 0 :=
  ⟨rangeFactor_apply large tens identifies_tens 3, rangeFactor_apply large tens identifies_tens 0⟩

/-- `augment` keeps the observation and adds the reports of the permitted tests. -/
example : augment large {2} (fun m i => m.val % i) 3 = (true, fun _ => 1) :=
  Prod.ext rfl (funext fun ⟨i, hi⟩ => by obtain rfl : i = 2 := hi; rfl)

/-- The test “parity” identifies the number. No test, or a test that repeats the observation, does
not. -/
example : Identifies (augment large {2} fun m i => m.val % i) id ∧
    ¬ Identifies (augment large ∅ fun m i => m.val % i) id ∧
    ¬ Identifies (augment large Set.univ fun m (_ : Unit) => large m) id := by
  refine ⟨(augment_identifies_iff ..).mpr fun m n ho ht => ⟨⟨2, rfl⟩, ?_⟩, fun h => ?_, fun h => ?_⟩
  · exact (by decide : ∀ m n : Fin 4, large m = large n → m ≠ n → m.val % 2 ≠ n.val % 2) m n ho ht
  · exact absurd (h 0 1 (Prod.ext rfl (funext fun i => i.2.elim))) (by decide)
  · exact absurd (h 0 1 rfl) (by decide)

/-! ### Experiments -/

open MeasureTheory

/-- A sample is a pair of numbers, `(m, k)` in the model `(m, k)`. Only the sum is read. -/
noncomputable def sums : Experiment (ℕ × ℕ) (ℕ × ℕ) ℕ where
  sampleLaw m := Measure.dirac m
  probability _ := inferInstance
  readout _ s := s.1 + s.2
  measurable_readout _ := by fun_prop

/-- The distribution of the readout is that of the sum, not that of the sample. -/
theorem law_sums (m : ℕ × ℕ) : sums.law m = Measure.dirac (m.1 + m.2) :=
  Measure.map_dirac' (by fun_prop : Measurable fun s : ℕ × ℕ => s.1 + s.2) m

/-- The event “the sum is 5” is certain in the model `(2, 3)` and impossible in `(2, 2)`. -/
example : sums.law (2, 3) {5} = 1 ∧ sums.law (2, 2) {5} = 0 := by
  simp [law_sums]

/-- So the distribution of the readout identifies the sum, but not the first number. -/
example : Identifies sums.law (fun m => m.1 + m.2) ∧ ¬ Identifies sums.law Prod.fst := by
  constructor
  · intro m n h
    rw [law_sums, law_sums] at h
    by_contra hne
    have := congrArg (· {n.1 + n.2}) h
    simp [hne] at this
  · intro h
    exact absurd (h (0, 1) (1, 0) ((law_sums (0, 1)).trans (law_sums (1, 0)).symm)) (by decide)

/-! ### Three mechanisms for two binary variables -/

open Confounding

/- With `root := false` variable `false` gets its value from the context and `true` from it. Setting
the root changes the child. Setting the child does not change the root. -/
#guard List.map ((binary false (fun u : Bool => u) fun _ x => !x).solve true) [false, true]
  = [true, false]
#guard List.map
    ((binary false (fun u : Bool => u) fun _ x => !x).response true (.single false false))
  [false, true] = [false, true]
#guard List.map ((binary false (fun u : Bool => u) fun _ x => !x).response true (.single true true))
  [false, true] = [true, true]

/-- The arrows of the three models. -/
example : (∀ p v, forward.graph.Adj p v ↔ p = false ∧ v = true) ∧
    (∀ p v, reverse.graph.Adj p v ↔ p = true ∧ v = false) ∧
    ∀ p v, ¬ confounded.graph.Adj p v := by
  simp [forward, reverse, binary, confounded]

/-- The probability of a value is the number of contexts that lead to it, out of eight. -/
theorem map_contextLaw {T : Type} [DecidableEq T] (f : Context → T) (t : T) :
    contextLaw.map f t = (Finset.univ.filter fun u => t = f u).card * fraction 1 8 := by
  rw [PMF.map_apply, tsum_fintype, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
  exact Finset.sum_congr rfl fun u _ => by congr

/- How many of the eight contexts lead to `X = x` and `Y = y`, without intervention: 3 if the values
are equal and 1 if they are not, for each of the three models. -/
#guard [forward, reverse, confounded].all fun m => [false, true].all fun x => [false, true].all
  fun y => (Finset.univ.filter fun u => (x, y) = observe (m.solve u)).card = if x = y then 3 else 1

/- The same for setting `X` to true: `Y` is true in 6, 4 and 4 contexts. For setting `X` to false:
in 2, 4 and 4. So `X` has an effect only in the first model. -/
#guard [true, false].map (fun x => [forward, reverse, confounded].map fun m =>
  (Finset.univ.filter fun u => (observe (m.response u (.single false x))).2 = true).card)
  = [[6, 4, 4], [2, 4, 4]]

/-- `outcomeUnderSetX` is the law of `Y` after setting `X`, in terms of these numbers. -/
example (m : Model Bool Context Bool) (y : Bool) : outcomeUnderSetX m y =
    (Finset.univ.filter fun u => y = m.response u (.single false true) true).card * fraction 1 8 :=
  map_contextLaw _ y

/-- A disturbance has the probability 1/4. -/
example : contextLaw.map disturbance true = fraction 1 4 := by
  rw [map_contextLaw,
    show (Finset.univ.filter fun u => true = disturbance u).card = 2 by decide]
  simp only [fraction, ← ENNReal.coe_natCast, ← ENNReal.coe_mul, ENNReal.coe_inj]
  norm_num

end CausalModelsTest.Sanity
