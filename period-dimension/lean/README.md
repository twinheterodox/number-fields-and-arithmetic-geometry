# The dimension of periods and semialgebraic volumes

[Hexagon 2612.01747v1](https://hexagonmath.org/2612.01747v1) · [Paper](../output/pdf/period-dimension.pdf) · [Statements](PeriodDimensionChallenge.lean) · [Solution](PeriodDimensionSolution.lean) · [Metadata](formalization.yaml)

**Conditional reduction.** These [ten statements](comparator.json) address the principal results of the abstract. Only the compact upper bound uses no additional input. The [statement file](PeriodDimensionChallenge.lean) gives the exact hypotheses. The [metadata](formalization.yaml) pairs each result with its external inputs and references.

| Result | What Lean proves | Inputs |
| --- | --- | --- |
| [upper](PeriodDimension/Region.lean) | Compact solid of volume $\pi^n$ in $n+1$ coordinates | None |
| [linear](PeriodDimension/Spectral.lean) | A weight bound transfers to the simple representation | Coefficient identity and joint operator |
| [pi_obstruction](PeriodDimension/Tate.lean) | Exclusion from the lower period span | Finite orbit and weight data |
| [pi_minimum](PeriodDimension/Minimum.lean) | The minimum is $n+1$ for $n\ge 1$. No plane region has area $\pi^2$. | Cylindrical decomposition, resolution, comparison, Tate orbit and stratum data |
| [volume_tower](PeriodDimension/Forms.lean) | An independent sequence of compact volumes of exact dimension $d+2$ over the enlarged field for $d+1$ coordinates, $d\ge 1$ | Volume comparison, simplex and subgraph data, curve and modular systems |
| [critical_field](PeriodDimension/Critical.lean) | All eleven critical values lie in the field generated over the algebraic numbers by twelve-dimensional volumes | Brown’s polynomial, simplex and subgraph data |
| [critical_parity](PeriodDimension/Critical.lean) | Independence over the enlarged field for eleven coordinates holds exactly at opposite parity | Brown’s polynomial, lower comparison, level-one and curve systems |
| [critical_compact](PeriodDimension/Twelve.lean) | A compact twelve-dimensional realization of $L(\Delta,11)$ | Jacobi identities |
| [critical_minimum](PeriodDimension/Twelve.lean) | The last value needs twelve dimensions | Jacobi, Brown, lower comparison and level-one data |
| [critical_effective](PeriodDimension/Twelve.lean) | Among these values only the last is a volume in any dimension | The preceding inputs and the Tate twist systems |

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

## Comparing volumes and periods

[Volumes](PeriodDimension/Volumes.lean) counts the coordinates **before** the final real coordinate. Membership in `volumes d` means finite Lebesgue volume in $d+1$ coordinates. The defining tests are arbitrary Boolean combinations of finitely many weak polynomial inequalities over the real algebraic numbers. The predicate `minimum n` includes a compact witness and excludes every smaller positive dimension, including unbounded sets of finite volume.

In [Slicing](PeriodDimension/Slicing.lean) the external `cylinders` premise supplies interval descriptions of finite fibres and semialgebraicity of the length graph. Lean calculates the lengths and applies Tonelli. The parameter $P(d)$ stands for the relative comparison entries of §2 in dimension at most $d$. The external `Resolution P` supplies resolved chart integrals for the graph, the dimension count, the local normal crossings expression on occupied orthants, and comparison for regular charts. Lean takes an integrable slice, bounds the absolute value of the continuous unit below on a compact interval and rules out every negative order. This yields the inclusion of all finite volumes in the algebraic span of $P(d)$. The geometry of the charts and relative chains is supplied. See [Coste, Theorems 2.6, 2.20 and 3.20](https://perso.univ-rennes1.fr/michel.coste/polyens/SAG.pdf), [Huber and Müller-Stach, §12.2](https://home.mathematik.uni-freiburg.de/arithgeom/preprints/buch-alt/buch-v2.pdf) and [Huber, Proposition 6.1 and Theorem 7.5](https://arxiv.org/abs/2204.01402v2).

For the reverse direction needed here, the input is a presentation of **holomorphic columns** by integrals of continuous semialgebraic coefficients on compact simplices in the indicated dimension. Scholl’s smooth projective varieties have that dimension. The passage to simplices uses the comparison and triangulation in Huber, Theorem 7.5 and p. 18. One can choose algebraic data for a finite semialgebraic description by real closed field transfer. Given these presentations and quantifier elimination for signed subgraphs, [Integrals](PeriodDimension/Integrals.lean) and [Padding](PeriodDimension/Padding.lean) integrate the positive and negative parts, add unit intervals and put the columns in the span of compact volumes.

## An infinite sequence over the enlarged field

[Curves](PeriodDimension/Curves.lean) defines `iterated` on arbitrary words of functions. The following specialization is needed for **both** `volume_tower` and `critical_parity`.

Take W at length r to consist exactly of pullbacks of r regular algebraic one-forms over the algebraic numbers along a common piecewise C¹ path on a smooth affine curve over the algebraic numbers, with ordinary algebraic endpoints. D consists of words admitting such a realization with distinct endpoints. Each pullback is continuous inside each smooth piece with finite one-sided limits, hence bounded. Their product is measurable and bounded on the ordered simplex of finite volume, hence absolutely integrable. In the pullback $\gamma^*\omega_i=h_i(t)\,dt$, set $h_i$ to zero off the parameter interval and at the finitely many breakpoints. Regularity on the curve excludes poles on the compact path image. The omitted parameter faces have measure zero. The empty word gives 1. Thus `iterated` computes the usual integral over $0<t_1<\cdots<t_r<1$. In particular `enlarged d W` takes the algebraic closure in $\mathbb C$ after adjoining precisely these integrals and the finite volumes in $d+1$ coordinates to the algebraic numbers.

These geometric choices and integrability are external. The first branch of `chen W D` accepts membership in D directly and imposes neither restriction on arbitrary functions. For a loop, use an auxiliary path to a different algebraic point on the same component. Concatenate the loop with that path and then traverse the auxiliary path backwards. Homotopy invariance on the curve removes the retracing, and Chen’s formula expresses the integral as a sum of products over all cuts, with each factor in D. This identity is the external second branch of `chen`.

Both results take `cylinders` and `Resolution P` for comparison of volumes with lower periods. For `volume_tower`, `signedGraphs` supplies the volume construction. The external `ModularFamily d P D` supplies new modular planes at fresh primes and the joint orbit, weight, graded path and inertia data for finite sets from lower periods, integrals from D and earlier comparisons, subject to the ramification bound. For `critical_parity` take $d=10$. Brown’s polynomial relates the critical values to the two coordinates. The premise `levelOne x P D` supplies a nonzero plane and the joint orbit with the Hodge weights, graded path filtration and full action for each finite subset of `P 10 ∪ curves D`.

The [joint data](PeriodDimension/Column.lean) supply compatible orbits on each finite collection. The blocks track a new two-dimensional representation, lower periods, paths and finitely many earlier entries. A basis change puts the new weights in the order $d+1,0$. The lower indices come from smooth projective strata as in §3. For paths the input gives a filtration whose graded infinitesimal actions factor through the lower block. These presentations use [Long and Le Blanc §8.1](https://hexagonmath.org/2612.01535v1), [Deligne and Goncharov §§3.3, 3.11 and Proposition 3.4](https://doi.org/10.1016/j.ansens.2004.11.001), Künneth and the comparison results above. The hypotheses include scalar extension, Lie projection and integration of square-zero directions.

[Forms](PeriodDimension/Forms.lean) uses one fresh prime for each finite set of earlier entries. At weight $d+2$, the newforms have level $q$ for even weight or $4q$ with the character modulo four for odd weight. We use availability for large primes, ramification bounds for finite systems, Scholl columns, conductor data and the individual image dichotomy. See [Ross, Theorem 1.2](https://arxiv.org/abs/2407.08881v2), [Scholl, Theorems 1.2.1 and 1.2.4 and §4.2.0](https://www.dpmms.cam.ac.uk/~ajs1005/preprints/mf.pdf), [Ribet §4 after Theorem 4.2](https://math.berkeley.edu/~ribet/Articles/motives.pdf) and [Loeffler §§2.2–2.4](https://arxiv.org/abs/1411.1789v2).

[Inertia](PeriodDimension/Inertia.lean) derives a nonidentity unipotent and excludes potential splitting. On the projected new and earlier blocks the supplied equations vanish on its powers. Lean proves they vanish on the entire line and uses the tangent lift. [Brackets](PeriodDimension/Tangent.lean), [weight separation](PeriodDimension/Gap.lean) and [the path filtration](PeriodDimension/Paths.lean) isolate both elementary directions while fixing all three other blocks. [Shears](PeriodDimension/Shears.lean) move a nonzero column. [Polynomial relations](PeriodDimension/Translate.lean) then give independence over the generated field. The [sequence argument](PeriodDimension/Tower.lean) extracts new compact volumes and passes to the relative algebraic closure.

## Ramanujan’s critical values

[Data](PeriodDimension/Data.lean) uses the infinite product on the imaginary axis and the Mellin representation of $L(\Delta,s)$, with Lean index $s-1$. The identification with analytic continuation is external. [Brown’s polynomial](PeriodDimension/Brown.lean) is an input with the two coefficient lists and the twist restored in the column. Lean checks all eleven coefficients, obtains the algebraic factors relating $\pi^{11-s} L(\Delta,s)$ to the two column entries and [transfers independence](PeriodDimension/Scaling.lean) in both directions. See [Brown (6.1)–(6.3) and §6.3](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/2120-01.pdf) and [Brown and Hain, Definition 1.5 and Theorem 1.7](https://arxiv.org/abs/1708.00652). The level-one input supplies the nonzero column and full traceless projection. At level one no nontrivial quadratic self-twist can have conductor dividing the level.

[Twist](PeriodDimension/Twist.lean) uses the compatible action of each twist by $1,\ldots,10$, with a cyclic representation and weight-zero vector before twisting. Lean derives the negative weight contradiction. For these positive values `effective` uses the volume characterization from [Viu-Sos, Theorem 1.1](https://arxiv.org/abs/1509.01097v4). Positivity of the classical Mellin integrals and that characterization are external.

The Jacobi premise supplies the bijection $t\mapsto K(1-t)/K(t)$, positivity, the derivative and the eta and theta identities in §7. See [DLMF §§19.4 and 19.7](https://dlmf.nist.gov/19.4), [§§20.4, 20.7 and 20.9](https://dlmf.nist.gov/20.9) and [§§23.15 and 23.17](https://dlmf.nist.gov/23.15). [Jacobi](PeriodDimension/Jacobi.lean) derives the factor $256$ and the normalization $8192/10!$. The [density estimate](PeriodDimension/Density.lean) and [product bound](PeriodDimension/Height.lean) give an explicit [polynomial description](PeriodDimension/SolidEleven.lean) of a compact region. [Twelve](PeriodDimension/Twelve.lean) checks its volume by integration.

The full reverse comparison for arbitrary relative periods, general π twists, the joint transcendence degrees and relation ideal, other examples and further explicit regions lie outside this selection.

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
