# A compact solid of volume pi to the nth power

[Hexagon 2612.01747v1](https://hexagonmath.org/2612.01747v1) · [Paper](../output/pdf/period-dimension.pdf) · [Statements](PeriodDimensionChallenge.lean) · [Proofs](PeriodDimension.lean) · [Metadata](formalization.yaml)

Lean constructs a compact region defined by polynomial inequalities in n + 1 coordinates and proves that its volume is pi to the nth power. It also derives minimality from a bounded-degree orbit identity.

## Scope

The volume calculation is unconditional. Minimality uses an abstract realization predicate, acceptance of the constructed solid, and a polynomial interpolation hypothesis from slicing and the period orbit argument. The arithmetic proof of that hypothesis, the lower period fields and the modular examples remain outside the proof.

| Lean theorem | Part of the paper checked |
| --- | --- |
| [`unit_integral`](PeriodDimension.lean#L30) | Section 1, one-variable integral by the arctangent |
| [`product_integral`](PeriodDimension.lean#L36) | Section 1, product integral on the unit cube |
| [`polynomial_region`](PeriodDimension.lean#L42) | Section 1, polynomial inequality for the subgraph |
| [`compact_solid`](PeriodDimension.lean#L48) | Section 1, compactness of the solid |
| [`exact_volume`](PeriodDimension.lean#L64) | Section 1, exact volume in dimension n + 1 |
| [`weight_obstruction`](PeriodDimension.lean#L81) | Section 4, obstruction to interpolation by lower weights |
| [`least_dimension`](PeriodDimension.lean#L90) | Section 4, least positive dimension from realization and bounded weights |

## Reproduce the checks

From this directory, with Lean and Mathlib pinned to 4.36.0, run

```sh
lake exe cache get
lake --wfail build PeriodDimensionSolution
lake build PeriodDimensionChallenge
sh compare.sh
```

The [Solution](PeriodDimensionSolution.lean) imports the proofs. The independent Challenge contains statement placeholders so Comparator can check the [target list](comparator.json) against a separate specification. The proof module contains no placeholders. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

The [comparison script](compare.sh) needs `leanexport` and the Lake Comparator command. It forwards extra options to Comparator. For independent replay, specify a local configuration with con-ron and nanoda alongside the Lean kernel.
