# Algebraicity and denominators of mock modular coefficients

[Paper on Hexagon](https://hexagonmath.org/2612.01764v1) · [Manuscript](../output/pdf/mock-modular-classification.pdf) · [Lean statements](MockCoefficientsChallenge.lean) · [Solution](MockCoefficientsSolution.lean) · [Metadata](formalization.yaml)

This project proves the denominator theorem and three conditional results about the positive Fourier coefficients of a harmonic weak Maass form of weight $-r$, where $r$ is a nonnegative integer. The [four public statements](comparator.json) correspond to the abstract of the paper.

| Result | What Lean proves | Additional inputs |
| --- | --- | --- |
| [Denominator growth](MockCoefficients/FrameDenominator.lean) · Theorem 5 | If every $a_n$ for $n>0$ is algebraic and the shadow is nonzero, a least common denominator $A_X$ exists at every cutoff and $\log A_X=\Theta(X)$. | None |
| [Classification](MockCoefficients/HeadlineRank.lean) · Theorem 1, positive indices | All positive coefficients are algebraic exactly when all polar coefficients at all cusps are algebraic and every active newform has CM. | Period data, period degree and the self-twist criterion |
| [Rank](MockCoefficients/HeadlineRank.lean) · Theorem 2, algebraic polar terms | The transcendence degree of the positive coefficient field is the number of active non-CM twist classes. This count also holds after adjoining $\pi$ to the base and coefficient fields. | The same three inputs |
| [Density](MockCoefficients/HeadlineDensity.lean) · Theorem 4, lower density | In each progression of positive indices, either all coefficients are algebraic or the transcendental coefficients have positive lower relative density. Polar terms are unrestricted. | The same three inputs and the reciprocal-prime sum below |

## Reading the statements

At infinity the period is a positive integer $w$. The integer $d$ clears the finite polar part. The function `positivePart w d r F G n` reads $a_n$ after subtracting the nonholomorphic correction determined by the shadow $G$. The sequence used for the field starts at $a_1$. The operator `anti` includes the factor $2$ in $2\partial_{\bar z}$.

We work on a principal congruence subgroup of level $M$. For classification and rank we take $w\mid M$ as in the paper and use the normalized shadow $M^{r+1}G(Mz)$ at level $M^2$. The basis in `decomposition` runs over normalized primitive forms $f$ and shifts $f(dz)$ with $\operatorname{level}(f)d\mid M^2$. The predicate `represents` requires each selected class to be occupied and every occupied non-CM class to be represented exactly once. Two forms are related by a twist when their eigenvalues agree after twisting at all but finitely many primes. CM is expressed by an odd quadratic self-twist.

## What the three reductions assume

These hypotheses are visible in the [Challenge](MockCoefficientsChallenge.lean). The [proof of independence](MockCoefficients/HeadlineInputs.lean) uses them to obtain independent slopes. The hypotheses concern primitive forms and their periods. They do not supply an expansion of the mock coefficients.

1. **Period data.** For each normalized newform of weight $r+2$, `PlaneInput` supplies a weak form with algebraic Fourier coefficients and zero constant at every cusp. Its class plus $b$ times the holomorphic class must equal a nonzero multiple of the antiholomorphic class. The condition `realizes` spells this out by an equivariant polynomial primitive. The Betti-to-de Rham matrix $X$ satisfies $(2\pi i)^{r+1}\det X\in\overline{\mathbb Q}$. Its inverse columns $w_0,p_0$ satisfy $p_0+bw_0=c Cw_0$ with an algebraic matrix $C$. Constructing these data and comparing the realizations remain external. See Sections 2–3 of the paper.
2. **Period degree.** For every family of $s$ pairwise twist-inequivalent non-CM newforms of that weight, `degreeInput` requires the entries of their matrices together with $2\pi i$ to have transcendence degree $1+3s$ over $\overline{\mathbb Q}$. Section 4 explains the period orbit argument. The [upstream newform statements](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Transcendence/MumfordTate/CForms/GroupClaims.lean) give the degree and determinant conventions. This package leaves the geometric comparison and the degree formula as hypotheses.
3. **Self-twists.** A nontrivial Dirichlet self-twist implies the existence of an odd quadratic self-twist. This is the direction `SelfCM s → CM s` of the criterion. See the self-twist and imaginary-field assertions in the upstream statements.
4. **Zero primes, for density only.** For each non-CM newform $f$ in the weight under consideration, `primeZeros` requires $\sum_{p:\,a_p(f)=0}1/p<\infty$. Section 7 uses [Serre, Theorem 15](https://www.numdam.org/articles/10.1007/BF02698692/) with the zero polynomial. The prime count is $O_f(x/(\log x)^{1+\delta})$ for some $\delta>0$, as in [Kowalski, Robert and Wu, (1.2)](https://ems.press/content/serial-article-files/38194?nt=1). Partial summation gives the required convergence. The finitely many primes dividing the level do not affect it. Lean takes this convergence as an explicit hypothesis. The progression argument and the sieve are proved in Lean.

## The denominator argument

Here $A_X$ is the least positive integer such that $A_X a_n$ is an algebraic integer for every $1\le n\le X$. The upper and lower bounds hold for all sufficiently large natural cutoffs at the original period. The paper applies [Wang, Yi and Zhang, Theorem 1.1](https://hexagonmath.org/2612.01203v1) to the first primitive. The Lean proof works directly in this setting. It uses [Wronskian multiplicity](MockCoefficients/WronskianConclusion.lean), [Taylor approximation](MockCoefficients/TaylorConclusion.lean) and [bounds on the dimension of a span](MockCoefficients/FrameConclusion.lean) to derive the lower bound. It does not assume a denominator estimate or claim the full generality of the cited theorem.

The comparison targets exclude the whole-series constant term, the finer coefficient expansion and support assertions, the existence of the density limit for algebraic polar terms, the family and residue-class corollaries, the lower-dimensional period fields and the Ramanujan example. The [provenance note](PROVENANCE.md) describes the adapted Lean sources.

## Reproduce the checks

From this directory, with Lean and Mathlib pinned to 4.36.0, run

```sh
lake exe cache get
lake --wfail build MockCoefficientsSolution
lake build MockCoefficientsChallenge
sh compare.sh
```

The [Solution](MockCoefficientsSolution.lean) imports the proofs. The independent Challenge contains statement placeholders so Comparator can check the [target list](comparator.json) against a separate specification. The proof module contains no placeholders. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

The [comparison script](compare.sh) needs `leanexport` and the Lake Comparator command. It forwards extra options to Comparator. For independent replay, specify a local configuration with con-ron and nanoda alongside the Lean kernel.
