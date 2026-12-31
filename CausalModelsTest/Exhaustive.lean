/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
import CausalModels
import Mathlib.Data.Fintype.Pi

/-! Exhaustive checks: all models with three binary variables, and all observations of and targets
on few models. -/

namespace CausalModelsTest.Exhaustive

open CausalModels

/-! ### All models with three binary variables

Every acyclic model with three binary variables can be numbered so that each variable depends only
on the earlier ones. In a fixed context the equations are then given by 1 + 2 + 4 = 7 bits. -/

/-- The model whose equations are the bits of `code`: bit `0` for the first variable, bits `1` and
`2` for the second one, bits `3` to `6` for the third one. -/
def model (code : ℕ) : Model (Fin 3) Unit Bool where
  graph := ⟨fun p v => p < v⟩
  acyclic := wellFounded_lt
  equation
    | 0, _, _ => code.testBit 0
    | 1, _, x => code.testBit (1 + (x ⟨0, by decide⟩).toNat)
    | 2, _, x => code.testBit (3 + (x ⟨0, by decide⟩).toNat + 2 * (x ⟨1, by decide⟩).toNat)

/-- All eight valuations. -/
def valuations : List (Fin 3 → Bool) :=
  (List.range 8).map fun k v => k.testBit v

/-- All 27 interventions: each variable is left alone or set to one of two values. -/
def settings : List (Setting (Fin 3) Bool) :=
  (List.range 27).map fun k v => [none, some false, some true].getD (k / 3 ^ v.val % 3) none

/-- The valuation obeys the intervention, and the equations of the variables that are not set. This
is written without `Model.solve` and `Model.intervene`. -/
def obeys (code : ℕ) (s : Setting (Fin 3) Bool) (x : Fin 3 → Bool) : Bool :=
  x 0 == (s 0).getD (code.testBit 0) &&
  x 1 == (s 1).getD (code.testBit (1 + (x 0).toNat)) &&
  x 2 == (s 2).getD (code.testBit (3 + (x 0).toNat + 2 * (x 1).toNat))

/- Search through all valuations: for all 128 models and all 27 interventions exactly one valuation
obeys, and it is `response`. -/
#guard (List.range 128).all fun k => settings.all fun s =>
  (valuations.filter (obeys k s)).map List.ofFn = [List.ofFn ((model k).response () s)]

/- Setting a variable never changes an earlier one. It changes a later one for some models. -/
#guard (List.range 128).all fun k => [false, true].all fun a =>
  (model k).response () (.single 1 a) 0 = (model k).solve () 0 &&
  (model k).response () (.single 2 a) 0 = (model k).solve () 0 &&
  (model k).response () (.single 2 a) 1 = (model k).solve () 1
#guard (List.range 128).any fun k => (model k).response () (.single 1 true) 2 ≠ (model k).solve () 2

/- Composition (Galles and Pearl): if `Y` has the value `y` after setting `X`, then setting `Y` to
`y` as well changes nothing. -/
#guard (List.range 128).all fun k => settings.all fun s => (List.finRange 3).all fun v =>
  let x := (model k).response () s
  List.ofFn ((model k).response () fun w => if w = v then some (x v) else s w) = List.ofFn x

/-! ### All observations and targets on four models -/

instance {M O T : Type} [Fintype M] [DecidableEq O] [DecidableEq T] (observe : M → O)
    (target : M → T) : Decidable (Identifies observe target) :=
  inferInstanceAs (Decidable (∀ m n, observe m = observe n → target m = target n))

instance {M O T : Type} [Fintype M] [DecidableEq O] [DecidableEq T] (observe : M → O)
    (target : M → T) (o : O) (t : T) : Decidable (t ∈ identifiedSet observe target o) :=
  inferInstanceAs (Decidable (∃ m, observe m = o ∧ target m = t))

/-- For all 16 observations and 16 targets with two values on four models, three formulations agree:
models that look alike have the same target value, one of the four functions of the observation
gives the target, and no observation leaves both values open. -/
example : ∀ observe target : Fin 4 → Bool,
    (Identifies observe target ↔ ∃ recover : Bool → Bool, ∀ m, recover (observe m) = target m) ∧
    (Identifies observe target ↔ ∀ o, ¬ (true ∈ identifiedSet observe target o ∧
      false ∈ identifiedSet observe target o)) := by
  decide +kernel

/-- Two tests. The report of the test `i` on the model `m` is one of the two components of `r m`. -/
def report (r : Fin 3 → Bool × Bool) (m : Fin 3) (i : Bool) : Bool := cond i (r m).1 (r m).2

instance (observe : Fin 3 → Bool) (r : Fin 3 → Bool × Bool) (p : Bool → Bool) :
    Decidable (Identifies (augment observe {i | p i = true} (report r)) id) :=
  decidable_of_iff (∀ m n, (observe m = observe n ∧
      ∀ i, p i = true → report r m i = report r n i) → m = n) <|
    forall₂_congr fun _ _ => imp_congr_left
      ⟨fun h => Prod.ext h.1 (funext fun i => h.2 i.1 i.2),
        fun h => ⟨congrArg Prod.fst h, fun i hi => congrFun (congrArg Prod.snd h) ⟨i, hi⟩⟩⟩

/-- For three models, all observations, all results of two tests and every set of permitted tests:
the model is identified exactly if the rows of the table of what is known are different, that is if
the table has three different rows. -/
example : ∀ observe : Fin 3 → Bool, ∀ r : Fin 3 → Bool × Bool, ∀ p : Bool → Bool,
    Identifies (augment observe {i | p i = true} (report r)) id ↔
      (Finset.univ.image fun m =>
        (observe m, p true && (r m).1, p false && (r m).2)).card = 3 := by
  decide +kernel

end CausalModelsTest.Exhaustive
