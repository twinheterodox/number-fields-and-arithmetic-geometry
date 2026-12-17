# A compact solid of volume $\pi^n$ and the period obstruction

[Hexagon 2612.01747v1](https://hexagonmath.org/2612.01747v1) · [Paper](../output/pdf/period-dimension.pdf) · [Statements](PeriodDimensionChallenge.lean) · [Solution](PeriodDimensionSolution.lean) · [Metadata](formalization.yaml)

The [three statements](comparator.json) cover the upper bound in Theorem 1.1 and an arithmetic step in its lower bound. **The least dimension of an arbitrary semialgebraic volume remains outside this formalization.** In particular the Lean results alone do not rule out a plane region of area $\pi^2$.

## A compact region in $n+1$ coordinates

[**upper**](PeriodDimension/Region.lean) proves the upper bound as stated for every positive integer $n$. The construction works also at $n=0$. In coordinates $(x_1,\ldots,x_n,z)$ the solid is given by

$$
0\le x_j\le 1,\qquad 0\le z,\qquad z\prod_{j=1}^n (1+x_j^2)\le 4^n.
$$

The proof supplies a finite set of multivariate polynomials with integer coefficients whose simultaneous nonpositivity defines the solid. This is a basic closed semialgebraic set over the real algebraic numbers. [The volume proof](PeriodDimension/Solid.lean) establishes compactness, integrates the height over the cube by taking products, and evaluates the one-variable integral of $4/(1+x^2)$ by the arctangent. No additional hypotheses are required.

## The linear argument in Section 4

[**linear**](PeriodDimension/Spectral.lean) proves a general implication about two complex representations $\rho$ on $T$ and $\sigma$ on $W$. Suppose every nonzero vector of $T$ generates it under the group and a nonzero matrix coefficient satisfies $r(\rho(g)v)=L(\sigma(g))$ for all $g$. Here $L$ is any linear functional on endomorphisms. Take $(X,Y)$ in the linear span of pairs $(\rho(g),\sigma(g))$. If $W$ is spanned by eigenvectors of $Y$ with eigenvalues in $0,\ldots,d$, every eigenvalue of $X$ is in the same interval. This excludes negative weights as well.

The [joint span](PeriodDimension/Joint.lean) is closed under multiplication. For a pair $(Z,0)$ in it, multiplication on both sides by group elements gives $r(\rho(g)Z\rho(h)v)=0$ for every $g,h$. Cyclicity applied twice forces $Z=0$. Lean then applies this result to the polynomial $\prod_{j=0}^d (x-j)$ evaluated on the pair. This proves the weight obstruction directly, without an interpolation hypothesis.

## From a period identity to a contradiction

[**pi_obstruction**](PeriodDimension/Tate.lean) is a conditional reduction. For any family of entries $z_i$ satisfying the following finite-system conditions and every $d<n$, it proves

$$
\pi^n\notin \operatorname{span}_{\overline{\mathbb Q}}\{z_i\}.
$$

* **Orbit condition.** For any finite set of entries take a common group, its representation $\sigma$ on their direct sum, the Tate character $\chi$ and linear forms $L_i$ on endomorphisms. All algebraic-coefficient polynomial relations among $\pi$ and these entries must persist at $\chi(g)\pi$ and $L_i(\sigma(g))$. The paired subalgebra consists of simultaneous evaluations, with zero in the first coordinate forcing zero in the second. The input is the finite-system case of [the period orbit theorem, Theorem 7.3 and §8.1](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026). An entry of $gM$ is linear in $g$ for a fixed comparison matrix $M$. Dividing the Tate period by the algebraic scalar $2i$ accounts for the normalization.
* **Weight condition.** The joint span for $\chi^n$ and $\sigma$ must contain $(nI,Y)$ with the stated eigenvector bound on $Y$. This uses the Sen operator with the convention that $\mathbb Q_2(-1)$ has weight one. See [Tang and Zou, Definition 4.2.2 and Proposition 4.2.3](https://www.math.uni-bielefeld.de/~hzou/assets/pdf/MTHK.pdf#page=22), citing Sen’s 1973 Theorem 1.1 and 1981 Theorem 11. The operator lies in the scalar extension of the Lie algebra. The linear span of the group contains its Lie algebra, since each linear equation on the group vanishes on tangent vectors at the identity. For the simultaneous complex realization one uses the rational group of the orbit theorem and extension of scalars. The geometric weight range is a separate input from Section 3 of the paper, using [Beilinson, Theorem 3.6](https://arxiv.org/abs/1102.1294v5) and the compactification and relative arguments there.

Lean extracts finite support from a proposed span membership, transports the resulting equation, forms a single functional $L$, and applies the linear argument to the one-dimensional representation $\chi^n$. Its weight $n$ exceeds $d$. In the general linear argument, the matrix coefficient identity and joint operator are hypotheses. In the Tate application, Lean derives the identity from the orbit condition.

The construction of compatible geometric presentations, weight comparison, slicing and resolution that put arbitrary finite volumes in the period span, the converse realization, the field tower, iterated integrals, modular examples and critical values of Ramanujan’s form remain outside this selection.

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
