# Forcing automorphy by congruences between endoscopic groups

**twinheterodox**<br>
Prepared with Codex

[Read the manuscript](output/pdf/e6-reciprocity.pdf) · [LaTeX](paper/e6-reciprocity.tex) · [Verification archive](output/e6-reciprocity-verification.zip) · [Sources](sources/README.md) · [Review scope](review/README.md)

Arrange nine integers in a square. If two row totals agree and the third differs by one, the sum of all the entries cannot be a multiple of three. The three column totals therefore cannot all agree.

**Theorem 1** applies this observation to two endoscopic groups of split E₈. We fix the Hecke eigenvalues and count how often nine local types occur. Computing a trace on the group of type A₈ gives the difference of one in the row totals. If the group of type E₆ + A₂ had no cusp form with the specified E₈ eigenvalues, the column totals would all agree. The congruence involves the counts. The eigenvalues agree exactly in characteristic zero.

**Theorem 2** deduces an infinite family of cases of reciprocity for split simply connected E₆ over the rationals. The Galois images have order 171. Each representation ramifies at 37 and one other prime q. For each we find a single cuspidal representation matching its Frobenius classes at **every unramified prime**. The proof gives existence without claiming uniqueness.

## Lean

The [Lean formalization](https://github.com/twinheterodox/number-fields-and-arithmetic-geometry/blob/61c01c6dc1a139bab52795b7a5614f1dbe5ac37d/e6-reciprocity/lean/README.md) proves a **conditional reduction of Theorems 1 and 2**. Both projections use the same multiplicity square. Its row totals force a contribution on each of H and J. For q = 647429, q = 4583 and infinitely many admissible primes q, the image has order 171 and finite centralizer. Ramification occurs exactly at 37 and q. One cusp for each q matches at every other prime.

The linked guide records the arithmetic, root and spectral data, example certificates and comparison theorems used in the proof. Their realization in the paper's setting and the separate length counterexample remain outside Lean.

## Reading guide

- Sections 1–3 state both theorems and explain which part of the Galois representation can vary without changing the E₆ target.
- Sections 4–6 turn the Fourier sums into cuspidal traces. Section 5.1 gives a counterexample to length invariance for a fixed subsystem in Lemaire–Mishra, version 3, page 55. Sections 5.2–5.3 give the transfer and trace calculations with separate normalizations in the target chambers.
- Sections 7–8 identify the linear representations and evaluate the weighted sum of the row totals in absolute value. One factor of one third is the endoscopic coefficient. Another comes from three determinant classes of automorphic functions.
- Sections 9–10 use the three-dimensional factor to determine the E₆ classes and keep the final level fixed as the auxiliary prime varies. Section 10.1 explains what the congruence would require in a different application.
- Appendix A supplies the arithmetic certificates for q = 647429 and q = 4583. At q = 4583 the unit b₁/b₀ fails the 691st-power test. Section A.3 shows how a second residue character cancels the obstruction.

## Reproduction

Run these commands in this directory.

~~~sh
python3 -IB checks/verify.py > observed.txt
diff -u checks/expected.txt observed.txt
python3 -B tools/build_paper.py
~~~

The standalone [checks](checks/README.md) need Python 3.10 or later and its standard library. The final command also needs ReportLab, pdfLaTeX with the packages in the source and Poppler's pdfinfo. The builder draws the diagram, compiles in two fresh directories, compares both PDFs and both archives byte for byte and runs the checks from the extracted archive. The [build record](paper/build-record.json) identifies the tested versions and outputs. Keep the parent repository's LICENSE and NOTICE in place for the build.

Project-owned material is distributed under the [Apache License 2.0](../LICENSE). See the [repository licensing guide](../LICENSING.md) and [NOTICE](../NOTICE). External works retain their own terms.
