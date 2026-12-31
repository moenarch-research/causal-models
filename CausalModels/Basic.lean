/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Structural causal models

A model has endogenous variables `V` with values in `A`, a directed graph on them, and for every
variable an equation that computes its value from a context `U` and the values of its parents.
The graph is well-founded, so every context has exactly one solution
(`Model.existsUnique_solution`); `V` need not be finite.

An intervention replaces some of the equations by constants. `Model.response u s` is the solution
in context `u` after the intervention `s`.

* `Model.response_forced`, `Model.response_unforced`: a variable that is set has the set value, and
  every other one still obeys its equation.
* `Model.response_eq_of_unaffected`: an intervention changes only descendants of what it sets.
* `Model.response_eq_solve`: setting variables to the values they have anyway changes nothing.
* `Model.responseLaw`: the distribution of an observation after an intervention, for a random
  context.

An edge permits an equation to use a parent; it does not say that it does. Nothing is assumed about
independence of the parts of a context.

## References

* J. Pearl, *Causality*, 2nd ed., Cambridge University Press, 2009, chapter 7
-/

@[expose] public section

namespace CausalModels

universe u v w

/-- A recursive structural causal model with endogenous variables `V`, contexts `U` and
values `A`. -/
structure Model (V : Type u) (U : Type v) (A : Type w) where
  /-- An edge `p → v` permits the equation of `v` to use the value of `p`. -/
  graph : Digraph V
  /-- There is no infinite regress of parents. -/
  acyclic : WellFounded graph.Adj
  /-- The equation of each variable. -/
  equation : (v : V) → U → ({p : V // graph.Adj p v} → A) → A

/-- An intervention: the variables that are set, with their values. -/
abbrev Setting (V : Type u) (A : Type w) := V → Option A

/-- The intervention that sets only `v`, to `a`. -/
def Setting.single {V : Type u} {A : Type w} [DecidableEq V] (v : V) (a : A) : Setting V A :=
  fun w => if w = v then some a else none

namespace Model

variable {V : Type u} {U : Type v} {A : Type w} (m : Model V U A) (u : U) (s t : Setting V A)

/-- `values` satisfies all equations in context `u`. -/
def Solution (values : V → A) : Prop :=
  ∀ v, values v = m.equation v u (fun p => values p.val)

/-- The solution in context `u`, computed along the graph. -/
def solve : V → A :=
  m.acyclic.fix (fun v previous => m.equation v u (fun p => previous p.val p.property))

/-- The values that `solve` computes satisfy all equations. -/
theorem solution_solve : m.Solution u (m.solve u) :=
  fun _ => WellFounded.fix_eq _ _ _

variable {m u} in
/-- Every solution is the one that `solve` computes. -/
theorem Solution.eq_solve {values : V → A} (h : m.Solution u values) : values = m.solve u := by
  funext v
  induction v using m.acyclic.induction with
  | h v ih =>
    rw [h v, m.solution_solve u v]
    congr 1
    exact funext fun p => ih p.val p.property

/-- Every context has exactly one solution. -/
theorem existsUnique_solution : ∃! values, m.Solution u values :=
  ⟨m.solve u, m.solution_solve u, fun _ => Solution.eq_solve⟩

/-- Replace the equations of the variables that `s` sets by constants. The graph stays the same;
the new equations ignore the parents. -/
def intervene : Model V U A :=
  { m with equation := fun v u parents => (s v).getD (m.equation v u parents) }

/-- The intervention that sets nothing does not change the model. -/
@[simp]
theorem intervene_none : m.intervene (fun _ => none) = m := rfl

/-- Two interventions in a row are one, in which the later one has priority. -/
theorem intervene_intervene :
    (m.intervene s).intervene t = m.intervene (fun v => (t v).or (s v)) := by
  unfold intervene
  congr 1
  funext v u parents
  cases h : t v <;> simp [h]

/-- The solution in context `u` after the intervention `s`. -/
def response : V → A :=
  (m.intervene s).solve u

theorem response_none : m.response u (fun _ => none) = m.solve u := rfl

variable {s} {v : V}

/-- After an intervention a variable that is set has the value that it was set to. -/
theorem response_forced {a : A} (h : s v = some a) : m.response u s v = a :=
  ((m.intervene s).solution_solve u v).trans (by simp [intervene, h])

/-- After an intervention a variable that is not set still obeys its equation, applied to the new
values of its parents. -/
theorem response_unforced (h : s v = none) :
    m.response u s v = m.equation v u (fun p => m.response u s p.val) :=
  ((m.intervene s).solution_solve u v).trans (by simp [intervene, h, response])

/-- A variable keeps its value if neither it nor an ancestor is set. -/
theorem response_eq_of_unaffected
    (h : ∀ p, Relation.ReflTransGen m.graph.Adj p v → s p = none) :
    m.response u s v = m.solve u v := by
  induction v using m.acyclic.induction with
  | h v ih =>
    rw [m.response_unforced u (h v .refl), m.solution_solve u v]
    congr 1
    exact funext fun p => ih p.val p.property fun q hq => h q (hq.tail p.property)

/-- Setting variables to the values that they have anyway changes nothing. -/
theorem response_eq_solve (h : ∀ v a, s v = some a → m.solve u v = a) :
    m.response u s = m.solve u := by
  refine (Solution.eq_solve (m := m.intervene s) fun v => ?_).symm
  cases hv : s v with
  | none => simpa [intervene, hv] using m.solution_solve u v
  | some a => simpa [intervene, hv] using h v a hv

variable (s) in
/-- The distribution of an observation after the intervention `s`, if the context is distributed
like `law`. -/
noncomputable def responseLaw {O : Type*} (law : PMF U) (observe : (V → A) → O) : PMF O :=
  law.map fun u => observe (m.response u s)

end Model

end CausalModels
