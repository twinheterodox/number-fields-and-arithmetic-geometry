# Simultaneous crossings of elliptic curve prime products

[Paper on Hexagon](https://hexagonmath.org/2612.04721v1) · [Source manuscript](https://github.com/twinheterodox/number-fields-and-arithmetic-geometry/blob/516ded1472104c3b135bdcc252803666c8158a4c/elliptic-prime-products/paper/elliptic-prime-products.tex) · [Seven statements](PrimeBandsChallenge.lean) · [Definitions](PrimeBandsDefinitions.lean) · [Comparison targets](comparator.json) · [Scope and credits](formalization.yaml)

**Conditional formalization of Theorems 1, 2 and 10 and Proposition 7.** Lean derives the four conclusions for data satisfying the explicit conditions in `PrimeBands.Inputs`. Instantiating the data from an elliptic curve over the rationals remains external. Three finite statements from Section 4 are proved with their original conditions. The conductor comparison, Proposition 8 on frequency, Corollary 9 on the limiting law and numerical examples are outside this selection. The [numerical checks](../checks/README.md) are separate.

## What Lean proves

All declaration names below belong to the namespace `PrimeBands`. In the statements `true` denotes the positive sign. Each finite list has indices `Fin n`.

| Paper | Lean statement | Conclusion under `Inputs` |
| --- | --- | --- |
| Theorem 1 | [`simultaneous_crossings`](Crossings.lean) | Arbitrarily large pairs, both signs for every curve, and a quantitative count, cutoff range and gap for every sufficiently large search bound. |
| Theorem 2 | [`trace_recovery`](Family.lean) | The centers of Theorem 1 with a common offset and width, simultaneous rounding at all primes through $M$, disjoint bands below $X$ and the exceptional measure at each center. |
| Proposition 7 | [`translated_product`](Inputs.lean) | A zero sum with a local mean-square truncation bound and the translated product estimate throughout the stated window at every qualifying return. |
| Theorem 10 | [`dyadic_means`](Inputs.lean) | Both signs for every real $1\le s<2\pi$, the second-order mean and its explicit absolutely convergent, nonconstant oscillating coefficient. |

For Theorems 1 and 2 fix any $0<\eta\le1/4$. For all sufficiently large $X$, `Crossings` gives at least $\exp((1-\eta)\log\log X)$ distinct positive integer centers and a common $t>0$. With $x_\pm=\exp(q\pm t)$ the cutoffs lie in $[\exp(\sqrt{\log X}),X]$, the relative gap is at most $8(\log\log\log X)^6/\log\log X$, and `Cross` gives the correct strict sign together with

$$
\left|\pm(R_E(x_\pm)-1)\log x_\pm-\log\log\log x_\pm\right|
\le\eta\log\log\log x_\pm .
$$

For every integer-valued $M(X)\to\infty$ with $M^3\log\log\log X/\log\log X\to0$, `Both` also gives a common $v\in J=[1/(8M),1/(4M)]$. At each retained center the widths where any reading fails have measure at most $\eta|J|$. Both signs use the actual half-open bands. Bad primes are omitted from the product but included among the traces to recover.

For Proposition 7 the zero sum $U$ is specified by its local mean-square approximation to $\sum_{0<\gamma\le T}2\sin(\gamma y)/\gamma$. If its squared return error on every unit interval is at most $D(\log T)^2/T$, the squared error of $W_{E,q}(t)$ against $U(t)+r_Et$ has integral at most $B(\log T)^2/T$ on each interval of length at most one in $[-\log T,\log T]$. Here $\log T\ge1$, $q\ge 2T$ and $B$ is independent of $T,q$ and the interval. [Applications](Applications.lean) and [Grid](Grid.lean) construct simultaneous returns for the application. Changing interval endpoints leaves these integrals unchanged.

For Theorem 10, `MeanLaw` specifies the $L^s$ bound with a single constant for the ratio and its reciprocal. The expansion is for the ratio itself, with remainder $O((\log X)^{-2})$. [Oscillation](Oscillation.lean) identifies the real coefficient with the two signed complex series in the paper, including multiplicities, and proves nonconstancy.

## What enters from outside Lean

The [source notes](../sources/README.md) give the paper's bibliography and the role of the cited elliptic RH and rank results. The parameters represent the conductor $N$, traces $a(p)$, analytic rank $r$, leading Taylor coefficient $L^*$ and positive ordinates of the completed function, with multiplicity. Lean forms the good-prime product from $(p+1-a(p))/p$ and computes

$$
C=\frac{\sqrt2\,e^{r\gamma_{\rm E}}}{L^*\prod_{p\mid N}(1-a(p)/p)},\qquad
B_E=\gamma_{\rm E}-\log\frac{\sqrt N}{2\pi}.
$$

Here $\gamma_{\rm E}$ is Euler's constant. `Inputs` asks for the following facts in this normalization. The project takes the specialized estimates below as inputs. The package does not construct a modular form or its zeros from a Weierstrass equation, verify the cited elliptic RH theorem or identify the analytic and algebraic ranks.

1. **Local coefficients.** The conductor and $C$ are positive. The integer traces obey Hasse's bound at good primes. For $L'/L(E,1+z)$, `Euler` takes prime-power support, $c(p)=-a(p)\log p/p$ at every prime, $c(p^2)=(2-a(p)^2/p)\log p/p$ at good primes and $|c(n)|\le2\log n/\sqrt n$ for $n\ge2$. See [Sheth, §1](https://arxiv.org/abs/2312.05236v4) and the paper's definition of $S$.
2. **Zeros.** `Ordinates` gives a positive sequence and exact finite sets of indices with $\gamma_j\le e^x$. For every finite set of indices and real $u$ it requires $\sum_j(1+(u-\gamma_j)^2)^{-1}\le\log(2+|u|)+C_0$ for a fixed $C_0\ge0$. This is the real-part bound from the centered Hadamard logarithmic derivative under elliptic RH. At $2+iu$ in the original normalization, the Euler term is bounded by absolute convergence and the gamma derivative contributes $\log(2+|u|)+O(1)$ by Stirling's formula. The omitted zero terms are nonnegative. See [Suzuki, (2.5)](https://arxiv.org/abs/2209.12832v2) and the completion in Section 2. [Poisson](Poisson.lean) integrates the bound to obtain the leading upper coefficient $1/\pi$ for the count of positive ordinates.
3. **Integrated explicit formula.** `IntegratedIdentity` uses [Suzuki, §3.1 and Theorem 4.1](https://arxiv.org/abs/2209.12832v2) in the normalization $F(s)=L(E,s+1/2)$ with gamma factor $\Gamma(s+1/2)$ and scale $\sqrt N/(2\pi)$. After pairing signs and isolating the central zero, the identity for $t>0$ is

   $$
   \frac r2t^2+\sum_j\frac{2(1-\cos(\gamma_j t))}{\gamma_j^2}
    =\sum_{2\le n\le e^t} c(n)(t-\log n)-B_Et+\sum_{k\ge1}\frac{1-e^{-kt}}{k^2}.
   $$

   [Explicit](Explicit.lean) proves the differentiated identity almost everywhere and obtains the reflected profile.
4. **Prime number theorems.** `ClassicalCoeff` and `Rankin` specify prime-power support and sizes bounded by $\log n$ and $4\log n$ respectively. Their prime coefficients are $\log p$ and, at good primes for the second sequence, $a(p)^2\log p/p$. For each full sequence $d$, `PNT` assumes $|\sum_{2\le n\le e^t}d(n)-e^t|\le K e^t/t^2$ for $t\ge1$. See [Kaneko and Thorner, Theorem 2.5](https://arxiv.org/abs/2203.09515v2), for the trivial pair and for the fixed unitary newform paired with its dual. The pole is simple. Any fixed exceptional exponent below one is absorbed into this weaker error, with a larger constant on bounded intervals.
5. **Normalization.** `OffExceptional` takes $R_E(e^t)\to1$ outside a measurable set of finite measure in $t$. [Sheth, Theorem B (4.2)](https://arxiv.org/abs/2312.05236v4) gives qualitative convergence under elliptic RH. The substitution $t=\log x$ converts logarithmic measure to length. Sheth includes $1-a(p)/p$ at bad primes, so removing those finitely many factors divides the leading constant by their product. No convergence rate is supplied.

## From the inputs to the results

[Comparison](Comparison.lean) combines partial summation, the treatment of powers and the two prime number theorems with [Normalize](Normalize.lean) to prove the sharp product estimate. [Translation](Translation.lean) transfers it to the common returns. The proof selects parameters with the desired error $\eta$ fixed. Write $L=\log\log\log X$. It uses $h=L^6/e^L$ and $T=e^L/(C_1L)$ for a fixed sufficiently large $C_1$ depending on the family and $\eta$. [Budgets](Budgets.lean) treats both $\log M\ge L/6$ and $\log M<L/6$. [Geometry](Geometry.lean) proves disjointness, [Deviation](Deviation.lean) converts logarithmic observations into signed relative errors, and [Family](Family.lean) combines the estimates.

## Finite results in Section 4

[PrimeBands](PrimeBands.lean) proves three statements for general data. The specializations to the product above are part of the family proof.

The finite results start with a set of positive integer centers $q$ in logarithmic coordinates and $n$ sets of data. For each curve, `Data` supplies a positive product $P$, a positive normalization $N(q)$ at positive centers, the profile constant $B_E$, an integer trace $a(p)$ and a sequence $S_k$. The sequence starts with $S_1=0$ and satisfies

$$
S_p-S_{p-1}=-a(p)\frac{\log p}{p}
$$

at every prime. Its increments at composite indices are unrestricted. In the paper $N(q)=C_E q^{r_E}$ and $S_k$ includes all prime powers through $k$. Good and bad primes have the same jump rule. A jump may vanish.

For $t>0$ and $s=\pm1$ the two functions being compared are

$$
s q\log\frac{P(\exp(q+st))}{N(q)}
\qquad\text{and}\qquad
S_{\lfloor\exp t\rfloor}-B_E-\log(1-\exp(-t)).
$$

Their difference is `residual`. The sign in front reflects the negative side back to positive coordinates. In Lean, `true` selects the positive side. Below, $B$ bounds an integral of the squared residual. It is distinct from the constant $B_E$ in the profile.

**Which centers count?** For the product ratio, take $Q$ with $q>0$ for every $q\in Q$. Then `Data.norm_pos` gives $N(q)>0$. The general estimate `common_offsets` also accepts a set containing zero. At $q=0$ the factor $q$ makes `observed` zero in Lean, even when $N(0)=0$ and the usual ratio is undefined. The paper uses only the positive-center case.

In [`joint_readings`](Geometry.lean#L119-L146), every original center satisfies $q\ge 2T$ with $T>0$. Thus every center is positive before we select the offset. The retained centers form a subset of $Q$, so they also satisfy the positivity condition in `common_width`.

### The finite estimates

1. **`PrimeBands.weighted_budget`** (Section 4.2). Suppose $M\ge2$ and $d$ has squared integral at most $B$ on every interval of length at most one in $[0,\log M+1/(4M)]$. For $J=(1/(8M),1/(4M)]$ the result is

   $$
   \int_J\sum_{p\le M}\left(\frac{p}{\log p}\right)^2
   \bigl(d(\log p+v)^2+d(\log p-v)^2\bigr)\,dv
   \le 96 B\left(\frac{M}{\log M}\right)^2 .
   $$

   Here and below $p$ runs over primes. For the proof, take the largest remaining prime $m$. The disjoint intervals about $\log p$ for $2m/3<p\le m$ fit in one unit interval. The estimate $(p/\log p)^2\le16Mp/(\log M)^2$ makes the contributions of successive groups decrease geometrically. Dividing by the length of $J$ gives the factor $M^3/(\log M)^2$ in the paper.

2. **`PrimeBands.common_offsets`** (Section 4.1 and the common choice in Section 4.2). Take $0<2h\le1/4$. Suppose every signed residual has squared integral at most $B$ over $(h,2h]$ at each given center. If $2nB\le h\rho\delta^2$ with $\delta>0$, some common $t$ there retains at least a fraction $1-\rho$ of the centers. For every retained center and curve, both signed observations differ from $\log(1/t)-B_E$ by at most $\delta+2h$. The proof bounds the smooth correction before the first prime.

3. **`PrimeBands.common_width`** (Section 4.2). Assume the window bound in the first result for each center, curve and sign. Take $\delta>0$ with

   $$
   192 n B (M/\log M)^2 \le |J|\rho\delta^2,
   \qquad 2\delta+6/M<1/2.
   $$

   Some $v\in J$ works at a fraction at least $1-\rho$ of the centers. At every such center, for every curve and prime $p\le M$, take either $z=\exp(q)p$ or $z=\exp(q)/p$. Then

   $$
   \left|-\frac{p q}{\log p}\log\frac{P(z\exp v)}{P(z\exp(-v))}-a(p)\right|
   \le 2\delta+6/M.
   $$

   Lean proves that nearest-integer rounding returns $a(p)$. For each original center the measure of widths failing the simultaneous conclusion is at most $\rho |J|$. The proof isolates the integer step, bounds the smooth term, cancels the normalization and controls the two measured endpoints.

The fraction bounds are useful when $0\le\rho<1$. Apply the width result to the centers retained by the offset result. This keeps the same offset while choosing one width for all the surviving centers. The two selections can use different tolerances and loss fractions. The half-open intervals in Lean are subsets of the paper's closed intervals with the same length and integrals.

## Reproduction

With Lean and Mathlib 4.36.0 and the locked dependencies, run the following from this directory.

```sh
lake --wfail build PrimeBandsSolution
sh compare.sh
```

The comparison requires Lean export and Comparator on the search path. The separate Challenge contains seven statement placeholders. The Solution contains no placeholders. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The independent checks used Lean, con-ron and nanoda on each of two machines.

Prepared with OpenAI Codex for twinheterodox. See the [review notes](../review/README.md) for the earlier auditor's contribution to Section 4.2. Project-owned code is covered by the [Apache License 2.0](LICENSE).
