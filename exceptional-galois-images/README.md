# Simultaneous adelic surjectivity for Yun's exceptional families

**twinheterodox**<br>
Prepared with Codex

[Manuscript](output/pdf/exceptional-galois-images.pdf) · [LaTeX source](paper/exceptional-galois-images.tex) · [Verification ZIP](output/exceptional-galois-images-verification.zip) · [References and proof dependencies](sources/README.md) · [Review scope](review/README.md)

Can the same Galois automorphism act trivially in one of Yun's exceptional systems and as any prescribed group element in another? Even if each individual image is full, a coincidence between their reductions could prevent this.

Theorem 1 gives a density-one set of positive integers and a single prime cutoff. For **all** the retained parameters and **all** larger primes together, the image of the absolute Galois group of the rationals is the full product of the integral groups of types G₂ and E₈. The number of omitted positive integers through N is O(N/log N).

Theorem 2 enlarges that same product to include rational parameters, omitting O(N²/log N) rationals of height at most N. The height is the larger of the absolute numerator and denominator in lowest terms. The second count by itself would allow all integers to be omitted. We retain the first bound on the integers.

The argument does not give a numerical cutoff. For Frobenius primes, the consequence is simultaneous realization of prescribed conjugacy classes in any **finite** list of finite quotients.

## Reading guide

- Sections 1–2 explain the quantifiers and why losing the inertia test at one arbitrary prime does not prevent separation on the integers.
- Sections 3–5 construct one integral model per family and coefficient prime and derive the local tests. Equation (6) projects to a single copy of the representation before any reduction.
- Sections 6–8 handle bad reduction at the coefficient prime and combine two counting arguments. One good specialization modulo a small auxiliary prime rules out proper parabolic images throughout the large-prime range.
- Sections 9–10 prove simultaneous independence and treat the additional complications for rational points.

## Lean

The [Lean formalization](https://github.com/twinheterodox/number-fields-and-arithmetic-geometry/blob/b5af32e7424f89428901a1f2847dccb30b62a451/exceptional-galois-images/lean/README.md) proves a **conditional reduction of Theorems 1 and 2**. One cutoff works for both groups. One Galois element realizes each prescription on the entire product. The rational set has exactly the chosen integers as its integral points, and both exceptional counts hold.

The proof uses explicit data for the integral groups and geometric systems, cohomological and local comparisons, and bounds for points and split primes. It applies Nori's theorem in the subgroup argument. The linked guide specifies each input and its source. The construction of those data for Yun’s systems, field consequences and numerical examples are outside this Lean proof.

## Reproduction

Run the following from this directory inside the repository.

~~~sh
python3 -IB checks/verify.py > observed.txt
diff -u checks/expected.txt observed.txt
python3 -B tools/build_paper.py
~~~

Only the last command needs ReportLab, pdfLaTeX with the packages listed in the source, and Poppler's pdfinfo. The [build record](paper/build-record.json) identifies the versions tested. The builder draws the diagram, compiles three passes in each of two fresh directories, compares the PDF bytes and the ZIP bytes, and reruns the extracted checks. Keep the repository LICENSE and NOTICE one directory above this directory when building. The standalone [checks](checks/README.md) need only Python 3.10 or later.

Project-owned material is distributed under the [Apache License 2.0](../LICENSE). See [NOTICE](../NOTICE) and the repository's [licensing guide](../LICENSING.md). External works retain their own terms.
