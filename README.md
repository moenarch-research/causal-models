# causal-models

[![CI](https://github.com/moenarch-research/causal-models/actions/workflows/ci.yml/badge.svg)](https://github.com/moenarch-research/causal-models/actions/workflows/ci.yml)

Structural causal models in Lean 4, on top of Mathlib.

**[Tour with examples](https://moenarch-research.github.io/causal-models/)** · [all definitions and theorems](https://moenarch-research.github.io/causal-models/reference/)

## Contents

| Module | What it covers |
| --- | --- |
| [`CausalModels.Basic`](CausalModels/Basic.lean) | models over a well-founded graph, their unique solutions, interventions and what these leave unchanged, distributions after an intervention |
| [`CausalModels.Identifiability`](CausalModels/Identifiability.lean) | when an observation determines a target, identified sets, experiments, and which further tests help |
| [`CausalModels.Confounding`](CausalModels/Confounding.lean) | three mechanisms with the same joint distribution and different effects; conditioning is not intervening |

For example:

```lean
theorem Model.existsUnique_solution : ∃! values, m.Solution u values
```

## Use

Add this to `lakefile.toml`:

```toml
[[require]]
name = "CausalModels"
git = "https://github.com/moenarch-research/causal-models"
rev = "v0.1.0"
```

Then `import CausalModels`, or a single module. Version 0.1.0 is built with Lean 4.37.1 and Mathlib v4.37.1. Names may still change before 1.0.

## Scope

Models are recursive: cyclic systems of equations are excluded. The do-calculus, d-separation and estimation from samples are missing.

## Related work

* [Causal-Inference-Lean](https://github.com/adamrsophie/Causal-Inference-Lean) has finite structural causal models with counterfactuals, twin networks and actual causes, the three rules of the do-calculus, and the back-door and front-door formulas.
* [CausalSmith](https://github.com/Jiyuan-Tan/CausalSmith) contains the library Causalean: structural causal models with general measures, the first rule of the do-calculus and restricted forms of the other two, identification, and estimation from samples.
* [formal-papers](https://github.com/google-deepmind/formal-papers), a large collection of formalised papers, has recursive structural causal models with their unique solutions and with interventions, and examples which show that observations do not determine the effects of interventions, nor these the counterfactuals. [formal-papers-2026](https://github.com/google-deepmind/formal-papers-2026) contains several definitions of actual cause (arXiv:2601.00507).
* [open-causal-science](https://github.com/snu-causality-lab/open-causal-science) collects results from papers on causal inference and causal discovery.

These projects cover much more than this library, which has only the basic definitions. Its notion of identification is stated for any class of models and any kind of observation, with a criterion for the further tests that help.

## Checks

CI builds the library with warnings as errors, runs the Batteries linters, and replays the proofs with `leanchecker`. A test makes sure that every declaration uses at most Lean’s standard axioms `propext`, `Classical.choice` and `Quot.sound`, so there is no `sorry`.

A second workflow runs `lake check --paranoid`. It replays the library, with everything it uses from Lean and Mathlib, through Lean’s kernel and the independent checkers lean4lean, nanoda, con-leche and con-ron.

To run the checks yourself:

```sh
lake exe cache get
lake build --wfail
lake test
lake lint
lake check --paranoid # slow, needs bubblewrap
```

## References

* J. Pearl, *Causality*, 2nd ed., Cambridge University Press, 2009

## Origin

The library started from material in [formal-logos](https://github.com/moritzbrantner/formal-logos) and is developed independently of it.

## Licence

[Apache 2.0](LICENSE)
