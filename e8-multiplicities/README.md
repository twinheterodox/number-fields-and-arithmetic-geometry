# A tenfold gap in cuspidal multiplicity on split E₈

**twinheterodox**<br>
Prepared with Codex

[Read the paper](output/pdf/e8-multiplicities.pdf) · [LaTeX](paper/e8-multiplicities.tex) · [Verification archive](output/e8-multiplicities-verification.zip) · [Sources](sources/README.md) · [Review scope](review/README.md)

Fix the local components of a cuspidal automorphic representation of split E₈ over the rationals everywhere except at 821 and 30347. For the data constructed in this paper, consider nine choices at each of those primes. We label the choices by pairs of residues modulo three. The expected partner of (1,2) is (2,1), and more generally the expected partner of each label is its negative.

All nine predicted pairs occur. If a single additional pair occurs, then **all 81 pairs occur**, and the nine predicted pairs occur at least twice. Counting copies in the cuspidal spectrum, the total jumps from nine to at least ninety.

**Theorem 1** determines all differences of multiplicities, for any number k of marked primes satisfying the conditions of the paper. A combination whose labels sum to zero occurs s + 1 times. Every other combination occurs s times, with the same nonnegative integer s for the fixed data. The total is therefore 9ᵏ⁻¹(1 + 9s).

**Theorem 2** gives a necessary condition for positive s. In the family with Galois group of order 1197, specified cuspidal representations would have to occur over fields of degrees 9, 63, 171 and 1197. Their incomplete adjoint Euler products would have poles at one of orders 8, 14, 80 and 248, respectively.

**Whether s can be positive remains open.** Both results use twisted spectral stabilization and the weighted fundamental lemma, including the [recent preprint of Halleck-Dubé](https://arxiv.org/abs/2611.26750v1).

## Lean

The [Lean formalization](https://github.com/twinheterodox/number-fields-and-arithmetic-geometry/blob/d79551ceaef8e23af68a59397ceab98392863423/e8-multiplicities/lean/README.md) proves **conditional reductions** of the ray construction in §2.1 and Theorems 1 and 2. It checks the selection of primes and the ray sum, the multiplicity formula and tenfold gap, the lower bounds for invariant dimensions and the splitting field consequence for positive s.

The guide states the arithmetic inputs, local transfer identities, pole bounds, stabilized expansions and field action data. Their realization for the fields and groups of the paper, the separate pole table and the numerical examples remain outside Lean.

## Reading guide

- Sections 1–2 give the two examples, the general family and the nine local choices.
- Sections 3–5 specify the trace distributions and transfer normalizations. They show how to read the nonconstant Fourier coefficients as nonnegative traces.
- Section 6 excludes positive-rank proper inducing groups. Sections 7–8 compare both proper endoscopic groups over the degree-nine field. A single linear contribution and a congruence determine all eight coefficients.
- Section 9 bounds s by the multiplicity of one specified principal series in the cuspidal spectrum over that field. Section 10 follows prescribed local data through the intermediate fields and computes the pole orders.

## Reproduction

Run from this directory with Python 3.10 or later. The finite checks have no package dependencies.

~~~sh
python3 -IB checks/verify.py > observed.txt
diff -u checks/expected.txt observed.txt
~~~

For the PDF and ZIP, use Python with ReportLab, pdfLaTeX with the packages in the source, and Poppler's pdfinfo.

~~~sh
python3 -B tools/build_paper.py
~~~

The script draws the two tables, compiles twice in separate temporary directories, compares the files and reruns the checks extracted from the ZIP. The [build record](paper/build-record.json) gives the tool versions and checksums. See the [verification guide](checks/README.md) for the scope of each calculation.

Project-owned material is under the [Apache License, Version 2.0](../LICENSE). Third-party sources retain their respective terms.
