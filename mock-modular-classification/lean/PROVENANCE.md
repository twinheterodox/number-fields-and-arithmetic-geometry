# Sources and adaptations

The OAI modules are a selection from [openai/math at d8a83e95f2784780115951f4e26343f0de305676](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Transcendence), distributed under the accompanying [Apache License 2.0](LICENSE). The Challenge restates the definitions of Laurent expansions, weak modular forms and normalized newforms from this source. The Solution uses its results on modular functions, coefficient fields and the newform decomposition.

The Lean 4.36.0 adaptations update Mathlib names and coercions, specialize upstream assembly lemmas and omit unused material. They do not establish a general period comparison theorem. The precise hypotheses on primitive period data, period degree and self twists are explicit in the Challenge. The density implication additionally requires convergence of the reciprocal sum over zero primes for non-CM newforms.


## Adapted dependency modules

- `OAI.NumberTheory.Transcendence.Curves.Cover.Branch`
- `OAI.NumberTheory.Transcendence.Curves.Cover.Splitting`
- `OAI.NumberTheory.Transcendence.Exponential.ME.Level`
- `OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurveExpansion`
- `OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurveGalois`
- `OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurveTaylor`
- `OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurveTorsion`
- `OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Theta`
- `OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Weighted`
- `OAI.NumberTheory.Transcendence.MixedTate.Modular.Exclusion`
- `OAI.NumberTheory.Transcendence.MixedTate.Modular.Galois`
- `OAI.NumberTheory.Transcendence.MixedTate.Modular.Hecke`
- `OAI.NumberTheory.Transcendence.MixedTate.Modular.Identification`
- `OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform`
- `OAI.NumberTheory.Transcendence.MixedTate.Modular.Pairing`
- `OAI.NumberTheory.Transcendence.MixedTate.Modular.Series`
- `OAI.NumberTheory.Transcendence.MixedTate.Modular.SimplicityInputs`
- `OAI.NumberTheory.Transcendence.MixedTate.Modular.Slash`
- `OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight`
- `OAI.NumberTheory.Transcendence.MixedTate.Rankin.Defs`
- `OAI.NumberTheory.Transcendence.MixedTate.Rankin.Domain`
- `OAI.NumberTheory.Transcendence.MixedTate.Rankin.Eis`
- `OAI.NumberTheory.Transcendence.MixedTate.Rankin.Growth`
- `OAI.NumberTheory.Transcendence.MixedTate.Rankin.Kernel`
- `OAI.NumberTheory.Transcendence.MixedTate.Rankin.Petersson`
- `OAI.NumberTheory.Transcendence.MumfordTate.CForms.Eichler`
- `OAI.NumberTheory.Transcendence.Shared.TaylorSeries`
