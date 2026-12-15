# Field separation and tail bounds for Ono sums

[Hexagon 2612.01793v1](https://hexagonmath.org/2612.01793v1) · [Paper](../output/pdf/ono-kloosterman-bessel-sums.pdf) · [Statements](OnoSumsChallenge.lean) · [Proofs](OnoSums.lean) · [Metadata](formalization.yaml)

Lean transfers transcendence of pi to a nonzero sum through the Fourier coefficient identity. It bounds a cubic tail and proves positivity at weight two from the stated estimates.

## Scope

The field, its elements, transcendence of pi over it and the Fourier identity are hypotheses. The period orbit argument, the Kloosterman and Bessel estimates supplying the bounds, and the independence and reconstruction results remain outside the proof.

| Lean theorem | Part of the paper checked |
| --- | --- |
| [`separation`](OnoSums.lean#L19) | Section 2, separation given the Fourier relation and transcendence of pi |
| [`cubic_partial`](OnoSums.lean#L31) | Section 3, telescoping finite bound |
| [`cubic_tail`](OnoSums.lean#L45) | Section 3, cubic majorant at most one quarter |
| [`tail_bound`](OnoSums.lean#L55) | Section 3, comparison for nonnegative series with powers at least three |
| [`seventh_term`](OnoSums.lean#L78) | Section 3, seventh-order term against the linear estimate |
| [`weight_two`](OnoSums.lean#L86) | Section 3, weight-two positivity from the three bounds |

## Reproduce the checks

From this directory, with Lean and Mathlib pinned to 4.36.0, run

```sh
lake exe cache get
lake --wfail build OnoSumsSolution
lake build OnoSumsChallenge
sh compare.sh
```

The [Solution](OnoSumsSolution.lean) imports the proofs. The independent Challenge contains statement placeholders so Comparator can check the [target list](comparator.json) against a separate specification. The proof module contains no placeholders. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

The [comparison script](compare.sh) needs `leanexport` and the Lake Comparator command. It forwards extra options to Comparator. For independent replay, specify a local configuration with con-ron and nanoda alongside the Lean kernel.
