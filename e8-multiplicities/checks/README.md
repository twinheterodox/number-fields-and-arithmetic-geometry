# Verification of the finite calculations

From the extracted archive root or the paper directory, use Python 3.10 or later with assertions enabled.

~~~sh
python3 -IB checks/verify.py > observed.txt
diff -u checks/expected.txt observed.txt
~~~

The calculation uses the standard library, reads no network data and requires no input files beyond the three scripts. The saved transcript is only for comparison.

| Location | What is checked |
|---|---|
| §§2.1–2.2 | In the nine periods of conductor 37, generate principal ideal witnesses for all 31 prime norms through the Minkowski bound. Test the two power residues of the specified unit for each of the three marked primes. |
| §§2.3, 5.3 | Check the 240 roots under all mutual reflections. Compute the two types of centralizer, rotate the three lines of type A₈ and recover the order 432 of the Weyl group at 37. |
| §6 | Independently generate the positive roots in simple coordinates. Use primitive columns of the adjugate Cartan matrices for the central directions. Check the seven inequalities in the table. |
| §7.3 | `flags.py` checks the order and orientation of the finite character in a small analogue. Over the field of eight elements it visits all 657 complete flags of a three-dimensional space. The six norm classes of GL₃ over the field of two elements include two different classes of order seven. Their different character values distinguish a character from its inverse. Entries of a trace are coefficients in the basis 1, ζ, …, ζ⁵ for a primitive seventh root ζ. |
| §8.4 | Try all 16 assignments of zero or one to four opposite pairs of nonidentity Fourier coefficients and all nine residues of the total modulo nine. Check the totals on formal arrays for one, two and three marks and s equal to zero, one and two. |
| §9.1 | `vertices.py` solves for the nine vertices in each of the six cyclic orientations and verifies the length correction with rational arithmetic. |
| §10 | Verify the highest-root marks, cyclic restriction fiber sizes and all adjoint weight counts for both orders 133 and 247. |

The finite flag example uses degree three in characteristic two as a check on the convention. The geometric argument in the paper uses degree nine at primes greater than 30. The global trace comparisons and the existence or absence of extra cusp forms are outside the scope of the programs. The counts in the opening diagrams are mathematical alternatives.

The period and scaled root routines adapt the author's checks in [Forcing automorphy by congruences between endoscopic groups](https://github.com/twinheterodox/number-fields-and-arithmetic-geometry/tree/main/e6-reciprocity/checks). Project-owned code, documentation and output are distributed under the Apache License, Version 2.0. The archive contains the full LICENSE and repository NOTICE. References retain their respective terms.
