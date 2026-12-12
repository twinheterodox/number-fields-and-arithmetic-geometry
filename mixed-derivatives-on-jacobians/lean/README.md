# Mixed derivative congruences on cyclotomic Jacobians

[Hexagon 2611.01311v1](https://hexagonmath.org/2611.01311v1) · [Manuscript](../paper/mixed-derivatives-on-jacobians.tex) · [Independent statements](MixedDerivativesChallenge.lean) · [Metadata](formalization.yaml)

**Scope.** Lean verifies the operator argument. For the applications to Jacobians, the geometric identities are hypotheses. In particular, the theorem [eleven](MixedDerivatives/Applications.lean) takes the short coefficient $10$, long coefficient $7$ and terminal contraction $-5$ as inputs. It then gives the valuation $11k+121m$ and normalized residue $5\cdot4^{k+m}$ for every pair of shifts $k,m\ge0$ from the starting orders $(11,9)$.

## What the inputs mean

In [Definitions](MixedDerivatives/Definitions.lean), the commuting integral operators form a commutative ring. An additive map $T$ applies an operator to a fixed function and evaluates the result at a mark. The map $\rho$ reduces values to the residue field. To read the exact valuation, the coefficient ring must be a domain with $p\ne0$ and the kernel of reduction must be the multiples of $p$.

Use zero-based indices with last index $l=h-1$. The link assumptions are

- `Short` gives $D_i^p=H_iD_{i+1}+pU_i$ for $i<l$.
- The last restricted power satisfies $p\mid D_l^p$.
- `Long` gives $D_l^{p^2}=p^p(vD_0+pV)$.

The natural numbers $H_i$ and $v$ lift the scalar residues. For the initial mixed derivative, `CartierData` gives the contraction identities after one derivative in the next direction kills the characteristic-$p$ power, and the terminal value $-dH_l$. The genus-three row only needs the terminal value in addition to the operator inputs.

## Proof guide

| Paper | Checked in Lean |
| --- | --- |
| Sections 1 and 3 | [Coefficients](MixedDerivatives/Coefficients.lean) proves that the binomial coefficients selected by the index congruences are units, including the doubling family. |
| Lemma 4.1 | [Bounds](MixedDerivatives/Bounds.lean) proves $p^c\mid D^n$ whenever $c(q-1)<bn$. [Iterate](MixedDerivatives/Iterate.lean) uses this bound on the error operator at every step. |
| Section 4 | [Binomial](MixedDerivatives/Binomial.lean), [Walk](MixedDerivatives/Walk.lean) and [Ends](MixedDerivatives/Ends.lean) control the short-link expansion and the last link. [Circuit](MixedDerivatives/Circuit.lean) obtains the same multiplier $v\prod_{i<l}H_i$ from every starting axis. |
| Theorems 1.1 and 3.1 | [Mixed](MixedDerivatives/Mixed.lean) multiplies the operator congruences and evaluates them. [Starting](MixedDerivatives/Starting.lean) derives the initial residue, the normalized formula and the criterion for exact valuation. [Applications](MixedDerivatives/Applications.lean) specializes to the doubling family. |
| Proposition 2.1 and Corollary 2.2 | [GenusThree](MixedDerivatives/GenusThree.lean) derives the first row reduction and the full lattice for the contraction $f$. [Applications](MixedDerivatives/Applications.lean) specializes to the two shifts of size 1330 at 11. |

The construction of the formal subgroup, the link identities on the Jacobian, the Cartier input, the coordinates of the regular marks, Taylor denominators and the numerical jet calculations remain outside these statements. The [computational checks](../checks/) test particular examples separately.

## Verification

From this directory with Lean 4.36.0 run

```sh
lake exe cache get
lake build MixedDerivativesSolution
sh compare.sh
```

The [solution](MixedDerivativesSolution.lean) imports the proofs. Only the separate Challenge contains proof placeholders. The [Comparator configuration](comparator.json) checks sixteen statements with the standard axioms of propositional extensionality, classical choice and quotient soundness.
