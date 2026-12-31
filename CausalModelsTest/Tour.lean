/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import CausalModels
import Mathlib.Tactic.DeriveFintype

/-!
# Can you stop a storm by holding the needle?

When the needle of the barometer falls, a storm is coming. That is a reliable rule. So why does
nobody hold the needle to prevent the storm?

Everybody knows the answer: the needle does not cause the storm. Both depend on the pressure of the
air. But this answer is not contained in the rule, and it is not contained in any table of
observations either. **Causal models** are a way to write it down, so that one can calculate what
happens if somebody interferes.
-/

namespace CausalModelsTest.Tour

open CausalModels Confounding
open scoped ENNReal

/-!
# Equations with a direction

```figure
p (1,0) "pressure" "low?"
b (0,1) "needle" "falls?"
s (2,1) "storm" "coming?"
p -> b
p -> s
caption: The needle and the storm have a common cause.
```

A causal model has variables, and each variable has an equation that computes its value from its
**parents**, the variables from which an arrow leads to it. What comes from outside the model is
called the **context**. Here the context says whether the pressure is low.

An equation is read from right to left, like an assignment in a program: “needle := pressure”. It
does not say that the pressure follows the needle.
-/

inductive Var | pressure | needle | storm
  deriving DecidableEq

open Var

/-- The equations. Every variable has the values `true` and `false`. The field `acyclic` says that
one does not come back to a variable by going from parent to parent. -/
def weather : Model Var Bool Bool where
  graph := ⟨fun p v => p = pressure ∧ v ≠ pressure⟩
  acyclic := Subrelation.wf
    (r := fun p v =>
      (if p = pressure then 0 else 1) < (if v = pressure then 0 else 1))
    (fun ⟨hp, hv⟩ => by simp [hp, hv]) (measure _).wf
  equation
    | .pressure, low, _ => low
    | .needle, _, parent => parent ⟨pressure, rfl, by decide⟩
    | .storm, _, parent => parent ⟨pressure, rfl, by decide⟩

/-- Pressure, needle and storm if the pressure is low. -/
def lowPressure : List Bool := [pressure, needle, storm].map (weather.solve true)

/-- info: [true, true, true] -/
#guard_msgs in
#eval lowPressure

/-!
In every context the equations have exactly one solution. The number of variables may even be
infinite. It is enough that there is no infinite chain from a variable to a parent, to a parent of
the parent, and so on.
-/

example {V U A : Type} (m : Model V U A) (u : U) : ∃! values, m.Solution u values :=
  m.existsUnique_solution u

/-!
# To interfere is to replace an equation

Now you hold the needle. What does that mean for the model? The needle no longer obeys its equation.
Replace this equation by “needle := up”, and leave all others as they are.

```figure
p (1,0) "pressure" "low"
b (0,1) "needle" "held" .mark
s (2,1) "storm" "comes" .accent
p -> b .dashed
p -> s
caption: The needle no longer listens to the pressure. The storm still does.
```

Such a change is an **intervention**. `response u s` is the solution in the context `u` after the
intervention `s`, and `.single needle false` is the intervention that sets only the needle.
-/

/-- info: [true, false, true] -/
#guard_msgs in
#eval [pressure, needle, storm].map (weather.response true (.single needle false))

/-!
The storm comes anyway. This is a case of a general theorem. An intervention changes only what comes
after it: a variable keeps its value if neither it nor any of its ancestors is set.
-/

example (low position : Bool) :
    weather.response low (.single needle position) storm =
      weather.solve low storm := by
  refine weather.response_eq_of_unaffected low fun p path => ite_eq_right ?_
  rintro rfl
  obtain h | ⟨q, path, rfl, -⟩ := path.cases_tail
  · cases h
  · obtain h | ⟨r, -, -, h⟩ := path.cases_tail
    · cases h
    · exact h rfl

/-!
# What would have happened

Anna and Ben throw stones at a bottle, and it breaks. Would it have broken if Anna had not thrown?
Questions about what did not happen are called **counterfactual**. The recipe is the same. Keep the
context as it was, change one equation, and solve again.
-/

inductive Throw | anna | ben | bottle
  deriving DecidableEq

open Throw

/-- The context says who wants to throw. The bottle breaks if at least one of them throws. -/
def stones : Model Throw (Bool × Bool) Bool where
  graph := ⟨fun p v => p ≠ bottle ∧ v = bottle⟩
  acyclic := Subrelation.wf
    (r := fun p v => (if p = bottle then 1 else 0) < (if v = bottle then 1 else 0))
    (fun ⟨hp, hv⟩ => by simp [hp, hv]) (measure _).wf
  equation
    | .anna, u, _ => u.1
    | .ben, u, _ => u.2
    | .bottle, _, parent =>
      parent ⟨anna, by decide, rfl⟩ || parent ⟨ben, by decide, rfl⟩

/-- Both want to throw, but Anna is held back: Anna, Ben, bottle. -/
def withoutAnna : List Bool :=
  [anna, ben, bottle].map (stones.response (true, true) (.single anna false))

/-- info: [false, true, true] -/
#guard_msgs in
#eval withoutAnna

/-!
Without Anna the bottle would have been broken too, and without Ben as well. Must we conclude that
neither of them had anything to do with it? Surely not. “It would not have happened without `A`”
is a good test for causes in many cases, but it fails if there is a second cause that stands ready.
The library can answer what would have happened. It has no definition of what *the* cause of an
event was.

# Three stories, one table

Where do the arrows come from? Can one find them by observing long enough? Suppose that you have
noted for many years on which days the needle fell and on which days there was a storm:

| | storm | no storm |
| --- | --- | --- |
| needle falls | 3/8 | 1/8 |
| needle does not fall | 1/8 | 3/8 |

Here are three models. In each of them one thing is a fair coin toss, and with probability 1/4 a
disturbance turns another value around.

* `forward`: the needle makes the storm.
* `reverse`: the storm moves the needle.
* `confounded`: both are computed from the same hidden bit.

All three give exactly this table. No number of observations can tell them apart.
-/

example : observational forward = observational reverse ∧
    observational forward = observational confounded := same_observational

/-- The first value says whether the needle falls, the second whether there is a storm. The number
`fraction 3 8` is the probability 3/8. -/
example (needle storm : Bool) : observational forward (needle, storm) =
    if needle = storm then fraction 3 8 else fraction 1 8 :=
  forward_observational needle storm

/-!
But they disagree about what happens if somebody pushes the needle down. Then the probability of a
storm is 3/4 in the first model and 1/2 in the two others.
-/

example : outcomeUnderSetX forward true = fraction 3 4 ∧
    outcomeUnderSetX reverse true = fraction 1 2 ∧
    outcomeUnderSetX confounded true = fraction 1 2 := intervention_masses

/-!
# Seeing is not doing

Look at the third model alone. On the days on which the needle has fallen, there is a storm with
probability 3/4. If you push the needle down, there is a storm with probability 1/2, as on any
other day. The first number is a **conditional probability**: it selects some of the days. The
second one is the effect of an intervention: it changes a day. To take the one for the other is the
mistake of the person who holds the needle.
-/

example : observedYGivenX confounded = fraction 3 4 ∧
    outcomeUnderSetX confounded true ≠ observedYGivenX confounded :=
  conditioning_disagrees_with_intervention

/-!
# When do the data suffice?

A quantity is **identified** by an observation if any two models with the same observation agree on
the quantity. The effect of pushing the needle is not identified by the table above:
-/

example : ¬ Identifies observational fun m => outcomeUnderSetX m true :=
  not_identifies_outcomeUnderSetX

/-!
What helps? One can make assumptions that exclude some of the models, for instance that a needle
does not make storms. What was identified stays so (`Identifies.restrict`), and more may become
identified. Or one can do further tests. Exactly those tests help that separate all models which
look alike so far and differ in the quantity. The theorem holds for any class of models `M`, any
observation, and any set of permitted tests.
-/

example {M O T I R : Type} (observe : M → O) (target : M → T) (permitted : Set I)
    (report : M → I → R) :
    Identifies (augment observe permitted report) target ↔
      ∀ m n, observe m = observe n → target m ≠ target n →
        ∃ i : permitted, report m i.val ≠ report n i.val :=
  augment_identifies_iff observe target permitted report

end CausalModelsTest.Tour
