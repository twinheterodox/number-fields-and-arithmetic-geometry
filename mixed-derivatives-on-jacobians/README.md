# Mixed derivative congruences on cyclotomic Jacobians

twinheterodox<br>
Prepared with Codex

[Read the paper (PDF)](output/pdf/mixed-derivatives-on-jacobians.pdf) · [LaTeX source](paper/mixed-derivatives-on-jacobians.tex)

How much does the direction of differentiation affect a Taylor coefficient of an Abelian function? On the Jacobian of $y^2=x^7-1$, let $F=x_1x_2x_3$ be the product of the three divisor abscissas. At $p=11$, start with the mixed derivative $D_2^{11}D_1^9F$. Its value is $5\bmod 11$ at every regular integral point in the divisor chart. Adding $1330$ to the first derivative order raises the valuation by exactly $11$. Adding it to the second raises the valuation by exactly $121$. Either step multiplies the normalized residue by $4\bmod 11$, however often the steps are combined.

Theorem 1.1 gives examples in arbitrarily many independent directions. Theorem 3.1 identifies the coefficient of the differential's de Rham class that decides whether the predicted valuation is exact.

## Lean formalization

[Hexagon 2611.01311v1](https://hexagonmath.org/2611.01311v1) · [Proof guide and statements](https://github.com/twinheterodox/number-fields-and-arithmetic-geometry/blob/cd22e5e306a8e139e449fddc05411756a2eac14c/mixed-derivatives-on-jacobians/lean/README.md)

Lean proves the operator recurrence, the simultaneous valuation criterion and the two-direction formula at 11 under explicit input identities. The geometric derivation of the operator links and starting contractions, and the numerical determination of the long coefficient, remain external.

## Reproducing the results

Run `make -B` from this directory to rebuild the ten-page PDF with GNU Make and pdfLaTeX. The source uses the AMS packages, Latin Modern, microtype, mathtools, booktabs, geometry, xcolor, hyperref, and bookmark.

Run `make check` for the six exact modular computations in the paper. They require Python 3.9 or later with NumPy, SciPy, and SymPy. These programs compute the multiplier at 11, test the long recurrence in moving-point and polynomial coordinates, check the four branch-point residues, and test the cohomological criterion in genus four and the three-direction example in genus seven.

The [independent audit program](checks/independent_audit.py) uses a second implementation. Run `python3 -B checks/independent_audit.py --long` to include both order-1341 tests. Their normalized residues are $9$ and $2$ modulo $11$. The [review record](review/scope.txt) identifies the edition and scope of the audits. The [source notes](sources/references.txt) identify the results used in the proofs.

## License

Project-owned material in this repository, including the corresponding files in earlier public versions and downloads, is available under the [Apache License, Version 2.0](LICENSE). Third-party material retains its own terms. Existing license grants continue to apply.
