# Verification of the 13 December 2026 draft

**Scope.** An independent AI audit examined the mathematics and exposition of the 18-page draft of 13 December 2026. It found no internal gap in Theorems 1.1–1.3 or Corollary 6.2. The audited statement of Theorem 1.3 singled out L(Δ,10) and L(Δ,11). The auditor identified the extension to all eleven critical values and the parity criterion. The expanded proof in Section 7.1 has been checked locally. It has not had a second independent review.

## Mathematics

The review distinguished three uses of geometry.

1. In Section 2, graph resolution preserves the number of integration variables. In the reverse direction the degree of a differential form in each affine chart bounds the simplex dimension even in high cohomological degree.
2. Sections 3–5 use Hodge–Tate weights first on representations, then on their endomorphisms. The relative groups are presented using simultaneous suspensions and their twists are undone before applying the weight bound. Arbitrarily long path integrals are handled by a filtration after fixing the curve cohomology. All relations use finitely many coefficients.
3. Section 6 uses inertia only in the projection onto the chosen modular factors. The argument for individual columns uses the algebraic coefficient projectors and a common embedding at 2. Section 7 uses the untwisted period matrix for the weight-eleven cohomology of Ramanujan’s form.

The audit checked both steps of Lemma 5.2. The weight obstruction preserves the new simple factors when one fixes the lower cohomology. Solvability then preserves them when one fixes the path integrals. Section 7.1 uses the independence of the two entries in the holomorphic column. Eliminating the other nine values by the exact parity relations leaves two independent variables, so no further polynomial relations are needed.

The audit checked the application of OpenAI’s Theorem 7.3 in Section 3. Its underlying proof was outside the review. [OpenAI’s verification statement](https://github.com/openai/math/blob/main/lean/docs/382.md#scope) excludes that theorem from the statements verified by Lean Comparator. This manuscript has no claim of formal verification or peer review.

## Numerical checks

From this project directory run `python3 checks/normalizations.py`. For all eleven integers the test compares the Mellin integral computed from the Euler product with an elliptic integral evaluated separately. It also recovers the two sets of rational period-polynomial coefficients up to scale. All relative errors tested were below 10⁻³⁸ on the reference run. The quadrature and finite product are numerical approximations without interval enclosures.

Run `python3 checks/interval_check.py` for an independent computation using integer intervals, rational arithmetic and analytic tail bounds. The program compares the Mellin and elliptic expressions in (2) at each index. The enclosures overlap with combined relative width below 10⁻⁶⁵ in all eleven cases. Multiplying the coefficient in (2) by 256 gives disjoint enclosures at every index. The [reference output](../checks/interval_check.txt) also records the exact Manin checks and the rational ratios from Brown’s period polynomial. Interval overlap tests agreement to the stated precision. The identities follow from the analytic calculations in Section 7.

## Exposition and production

The intended reader knows algebraic cohomology and modular Galois representations. The disk example separates volume degree from field generation. The surface example explains why the lower periods may ramify at the very primes used to separate the newforms. The final construction records the height bound and scaling needed for compactness. The three-pass build checks warnings, PDF metadata and unresolved references.
