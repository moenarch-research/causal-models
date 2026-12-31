/-
Copyright (c) 2026 Moritz Brantner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Brantner
-/
module

public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Order.Setoid.Basic

/-!
# Identifiability

Let every model in a class `M` have an observation and a target value. The target is identified if
the observation determines it: `Identifies observe target`. This is the same as being a function of
the attained observations (`range_factor_iff`), and as leaving one value open for each of them
(`identified_singleton_iff`).

To restrict the class, use a subtype of `M`; `Identifies.restrict` says that this keeps
identified what was. `augment_identifies_iff` says which further tests identify a target.
-/

@[expose] public section

namespace CausalModels

variable {M O T I R : Type*}

/-- Models with the same observation have the same target value. -/
def Identifies (observe : M → O) (target : M → T) : Prop :=
  ∀ m n, observe m = observe n → target m = target n

/-- The target values of the models with observation `o`. It is empty if there are none. -/
def identifiedSet (observe : M → O) (target : M → T) (o : O) : Set T :=
  target '' (observe ⁻¹' {o})

/-- An identified target as a function of the models up to observational equivalence. It uses no
choice. -/
def quotientFactor (observe : M → O) (target : M → T)
    (h : Identifies observe target) : Quotient (Setoid.ker observe) → T :=
  Quotient.lift target h

/-- An identified target as a function of the attained observations. -/
noncomputable def rangeFactor (observe : M → O) (target : M → T)
    (h : Identifies observe target) : Set.range observe → T :=
  quotientFactor observe target h ∘ (Setoid.quotientKerEquivRange observe).symm

/-- At the observation of a model `rangeFactor` has the target value of the model. -/
theorem rangeFactor_apply (observe : M → O) (target : M → T)
    (h : Identifies observe target) (m : M) :
    rangeFactor observe target h ⟨observe m, ⟨m, rfl⟩⟩ = target m := by
  have eq : Setoid.quotientKerEquivRange observe ⟦m⟧ = ⟨observe m, ⟨m, rfl⟩⟩ :=
    Subtype.ext rfl
  rw [rangeFactor, Function.comp_apply, ← eq, Equiv.symm_apply_apply]
  rfl

/-- The target is identified iff it is a unique function of the attained observations. -/
theorem range_factor_iff (observe : M → O) (target : M → T) :
    (∃! recover : Set.range observe → T, ∀ m,
      recover ⟨observe m, ⟨m, rfl⟩⟩ = target m) ↔ Identifies observe target := by
  constructor
  · rintro ⟨recover, h, _⟩ m n same
    exact (h m).symm.trans ((congrArg recover (Subtype.ext same)).trans (h n))
  · intro h
    refine ⟨rangeFactor observe target h, rangeFactor_apply observe target h, ?_⟩
    intro recover hRecover
    funext ⟨_, m, rfl⟩
    exact (hRecover m).trans (rangeFactor_apply observe target h m).symm

/-- The target is a function of all observations, attained or not, iff it is identified and there
is a value to give to the unattained ones. The function need be neither measurable nor
computable. -/
theorem total_factor_iff (observe : M → O) (target : M → T) :
    (∃ recover : O → T, ∀ m, recover (observe m) = target m) ↔
      Identifies observe target ∧ (Nonempty T ∨ IsEmpty O) := by
  classical
  constructor
  · rintro ⟨recover, h⟩
    refine ⟨fun m n same => (h m).symm.trans ((congrArg recover same).trans (h n)), ?_⟩
    rcases isEmpty_or_nonempty O with empty | inhabited
    · exact Or.inr empty
    · obtain ⟨o⟩ := inhabited
      exact Or.inl ⟨recover o⟩
  · rintro ⟨h, inhabited | empty⟩
    · obtain ⟨fallback⟩ := inhabited
      refine ⟨fun o => if ho : o ∈ Set.range observe then
        rangeFactor observe target h ⟨o, ho⟩ else fallback, ?_⟩
      intro m
      simpa only [dite_eq_left (Set.mem_range_self m)] using rangeFactor_apply observe target h m
    · exact ⟨fun o => (empty.false o).elim, fun m => (empty.false (observe m)).elim⟩

/-- Propositions are recoverable up to equivalence under the same condition, and without a
default value. -/
theorem prop_factor_iff (observe : M → O) (p : M → Prop) :
    (∃ criterion : O → Prop, ∀ m, criterion (observe m) ↔ p m) ↔ Identifies observe p := by
  constructor
  · rintro ⟨criterion, h⟩ m n same
    exact propext ((h m).symm.trans (same ▸ h n))
  · intro h
    exact ⟨fun o => ∃ m, observe m = o ∧ p m, fun m =>
      ⟨fun ⟨n, hn, hp⟩ => (h n m hn).mp hp, fun hp => ⟨m, rfl, hp⟩⟩⟩

/-- The target is identified iff every attained observation leaves one value open. -/
theorem identified_singleton_iff (observe : M → O) (target : M → T) :
    (∀ m, identifiedSet observe target (observe m) = {target m}) ↔ Identifies observe target := by
  constructor
  · intro h m n same
    have mem : target n ∈ identifiedSet observe target (observe m) := ⟨n, same.symm, rfl⟩
    rw [h m] at mem
    exact mem.symm
  · intro h m
    ext t
    constructor
    · rintro ⟨n, hn, rfl⟩
      exact h n m hn
    · intro ht
      exact ⟨m, rfl, ht.symm⟩

/-- Assumptions that exclude models can only shrink the identified set. -/
theorem identifiedSet_restrict {observe : M → O} {target : M → T} {p : Set M} (o : O) :
    identifiedSet (fun m : p => observe m.val) (fun m => target m.val) o ⊆
      identifiedSet observe target o := by
  rintro _ ⟨m, hm, rfl⟩
  exact ⟨m.val, hm, rfl⟩

/-- A target that is identified in a class of models is identified in every subclass. -/
theorem Identifies.restrict {observe : M → O} {target : M → T}
    (h : Identifies observe target) (p : Set M) :
    Identifies (fun m : p => observe m.val) (fun m => target m.val) :=
  fun m n same => h m.val n.val same

open MeasureTheory

/-- For every model, a probability measure on the samples and a measurable readout of them. -/
structure Experiment (M S O : Type*) [MeasurableSpace S] [MeasurableSpace O] where
  /-- The distribution of the samples. -/
  sampleLaw : M → Measure S
  probability : ∀ m, IsProbabilityMeasure (sampleLaw m)
  /-- What is observed of a sample. -/
  readout : M → S → O
  measurable_readout : ∀ m, Measurable (readout m)

/-- The distribution of the readout. -/
noncomputable def Experiment.law {S : Type*} [MeasurableSpace S] [MeasurableSpace O]
    (e : Experiment M S O) (m : M) : Measure O :=
  Measure.map (e.readout m) (e.sampleLaw m)

/-- The target is a unique function of the distribution of the readout iff models with the same
distribution have the same target value. Estimation from finitely many samples is another matter. -/
theorem Experiment.statistical_factor_iff {S : Type*} [MeasurableSpace S] [MeasurableSpace O]
    (e : Experiment M S O) (target : M → T) :
    (∃! recover : Set.range e.law → T, ∀ m,
      recover ⟨e.law m, ⟨m, rfl⟩⟩ = target m) ↔
      ∀ m n, e.law m = e.law n → target m = target n :=
  range_factor_iff e.law target

/-- The observation together with the reports of the permitted tests. -/
def augment (observe : M → O) (permitted : Set I) (report : M → I → R)
    (m : M) : O × (permitted → R) :=
  (observe m, fun i => report m i.val)

/-- Further tests identify the target iff every two models that agree in the observation and differ
in the target are separated by a permitted test. -/
theorem augment_identifies_iff (observe : M → O) (target : M → T)
    (permitted : Set I) (report : M → I → R) :
    Identifies (augment observe permitted report) target ↔
      ∀ m n, observe m = observe n → target m ≠ target n →
        ∃ i : permitted, report m i.val ≠ report n i.val := by
  classical
  constructor
  · intro h m n same diff
    by_contra hn
    push Not at hn
    exact diff (h m n (Prod.ext same (funext hn)))
  · intro h m n same
    by_contra diff
    obtain ⟨i, hi⟩ := h m n (congrArg Prod.fst same) diff
    exact hi (congrFun (congrArg Prod.snd same) i)

end CausalModels
