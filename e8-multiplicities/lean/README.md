# A tenfold gap in cuspidal multiplicity on split E₈

**twinheterodox** · [Hexagon 2612.12915v1](https://hexagonmath.org/2612.12915v1) · [Statements](MultiplicityChallenge.lean) · [Proofs](Multiplicity/Main.lean)

Lean checks three **conditional reductions**. The [definitions](Multiplicity/Definitions.lean) use finite data for the arithmetic and trace comparisons of the paper. Realizing those data for the specified fields and representations remains outside Lean. The [alignment and sources](formalization.yaml) list the additional inputs separately for each result.

## Selecting the primes

**Multiplicity.marked_family** covers the ray sum in §2.1. Write r = k + 1 for the number of marked primes, so one mark is allowed. The pairs (n, h) are (133, 23) and (247, 42). The input `Supply` gives unit coordinates, a Frobenius test and the consequence of Kummer theory, Chebotarev and the quadratic norm calculation. For a lift exponent divisible by n and congruent to 1 modulo 18, infinitely many primes above 30 pass the test, are h modulo n and 2 modulo 3, and kill twice every unit coordinate.

[Family](Multiplicity/Family.lean) uses exponent 1729 for both choices, selects r distinct primes, inverts two modulo n and proves that the sum of the residue coordinates kills the units. The sum respects the action by h and maps each coordinate onto the cyclic quotient. The class number computation, interpretation of the residue maps and class field construction of the extension are external.

## Multiplicities and the gap

**Multiplicity.tenfold_gap** treats Theorem 1 for all r. Each label belongs to D = (ℤ/3ℤ)². The array m counts cuspidal copies for the fixed local data, including one choice of orientation at all marks. Lean proves that a single natural number s works for every tuple x.

- If the label sum vanishes, m(x) = s + 1. Otherwise m(x) = s.
- The total is 9^(r−1)(1 + 9s). If s vanishes, each predicted tuple occurs once and every other multiplicity vanishes. If s is positive, every tuple occurs and the total is at least 10 · 9^(r−1).

Here is where the trace inputs enter.

1. [Trace](Multiplicity/Trace.lean) starts with the ordinary expansion, its phases, the common identity term, the factor 1/3 and the character terms in the residual means. The count of matching chambers times the stabilizer order is 432. Lean normalizes the resulting Jacquet weights and cancels the noncentral character averages.
2. [Norm](Multiplicity/Norm.lean) takes paired stabilized expansions with matched full norm terms and the character description of proper terms. The center divisors are nine for the smaller group and one for the ambient group. The local flag identity, measures and geometric comparison are inputs. Twisted stabilization uses the weighted fundamental lemma, including [Halleck-Dubé, §1.14](https://arxiv.org/abs/2611.26750v1).
3. [Obstruction](Multiplicity/Obstruction.lean) rules out inducing supports with roots from the pole inequalities for the linear factors and the seven branching cases. [Cyclic](Multiplicity/Cyclic.lean) uses injective pullback for each twist, the central character rule, Weyl averaging, determinant nine, unitary bounds and regular inertia matching. These give diagonal support and bounds between zero and one for the normalized nonidentity weights.
4. [Witness](Multiplicity/Witness.lean) obtains a positive diagonal contribution. It uses the regular character norm and subfield estimates, cyclic induction with the specified local types, translation of level vectors and the decomposition of restricted evaluation into rows.

[Law](Multiplicity/Law.lean) gives a short alternative to the cyclotomic congruence argument. For nonzero label sum d, six times the integral difference m(0) − m(x) is a sum of six weights, one for each frequency pairing nontrivially with d. A positive summand forces all six weights to equal one. Any two such sets overlap, so that equality propagates to every nonzero sum. Each prefix has exactly one completion with sum zero, which gives the total.

## The splitting field

**Multiplicity.splitting_field** proves the inequalities of Theorem 2 in the same model. It identifies s with the multiplicity of the tuple beginning with (1, 0) and zero elsewhere. For i dividing j dividing n, the subspace of Uⱼ fixed over Dᵢ has dimension at least dim Uᵢ, which is at least s. Positive s gives a cuspidal copy over the splitting field with identity finite classes and real spherical parameters zero. Both degrees n are included.

[Vertex](Multiplicity/Vertex.lean) uses the inversion fractions, permutation and phase data of the local cells. [First](Multiplicity/First.lean) uses the ambient expansion, nonnegative companion multiplicities, a bounded torus orbit and the decomposition by uniformizer extensions to bound the first dimension. [Matching](Multiplicity/Matching.lean) uses the elliptic power action modulo 60, matching of individual test terms, unique ambient images, repeated chamber counts and the regular and trivial torus data of §10. Lean reindexes the elliptic terms and handles the toral terms at the generator steps.

[Action](Multiplicity/Action.lean) and [Tower](Multiplicity/Tower.lean) work in eigenbases of the normalized unitary actions. The cuspidal interpretation of the spaces, zero real parameters and the finite norm exponent formula are inputs. Lean derives the dimension bounds by trace comparison and cyclic averaging, and computes the finite classes at the top level.

The local and global comparisons above include paper-specific calculations as well as literature results. Their validity for split E₈ and the construction of the field action remain to be formalized. The numerical illustrations, separate adjoint pole table and stronger observation about invariants over the degree-nine field are outside this selection. Whether s can be positive remains open.

## Reproduction

Use the pinned Lean toolchain, Lake manifest, Comparator and its checkers. From this directory run

```sh
lake --wfail build MultiplicitySolution
printf 'import MultiplicitySolution\n#print axioms Multiplicity.marked_family\n#print axioms Multiplicity.tenfold_gap\n#print axioms Multiplicity.splitting_field\n' | lake env lean --stdin
sh compare.sh
```

The independent challenge imports only Mathlib. Its three statement placeholders are confined to that file. The solution uses only the permitted axioms `propext`, `Classical.choice` and `Quot.sound`.
