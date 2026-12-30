# Exact checks for Forcing automorphy by congruences between endoscopic groups

Run from the top of the extracted archive or from the paper directory.

~~~sh
python3 -IB checks/verify.py > observed.txt
diff -u checks/expected.txt observed.txt
~~~

Use Python 3.10 or later with assertions enabled. There are no package, network or random inputs. The program regenerates the norm witnesses, so the saved transcript is only for comparison.

| Function | Calculation |
|---|---|
| class_check | Appendix A.1. Enumerate the 31 prime norms through the Minkowski bound. Find witnesses using fraction-free determinants in the nine periods. |
| unit_rank | Appendix A.2. Compute the two eight-by-eight residue matrices. Their determinants modulo 13 and 19 are 4 and 8. |
| residue | Check the exact residue conditions for q = 647429 and 4583 in the full cyclotomic quotient ring, together with the coefficients on orbits of lengths three and nine. At 4583 the nineteenth-power test succeeds. The unit b₁/b₀ fails the 691st-power test. The checker forms the ratio using the product of the four factors 1 + Xᵃ, verifies the product against b₁, and computes the three conjugates of its power symbol. Their trace is 2141, their second elementary symmetric sum is 2330 and their product is one. |
| markings | Check the 240 roots, their 57,600 pairwise reflections, the determinant and the Fourier orthogonality relations. Root vectors use three times the actual coordinates. |
| root_tests | Compute the roots trivial on the two cyclic factors, all six individual labels and the sixth-power test for both examples. |
| order_nine | Determine the fixed root components. Starting at one ordered adjacent pair, close under all twenty fixed-root reflections and compare with the full list of 216 pairs. |
| lengths | Section 5.1. Reflect the given cocharacter in the first projected triple. The ambient length stays 42,888, while the two lengths for the fixed A₈ are 10,758 and 11,010. |
| counts | Check the finite stabilizer arithmetic, unit-cube index and scalar cancellation in the proof of Theorem 1. |
| row_totals | Enumerate the six possible ordered triples of row totals after subtracting the minimum, given the squared norm one from Section 1.1. |

The integer calculations certify the explicit examples and reproduce finite steps of the argument. They cannot establish a trace identity, compute the actual automorphic spectrum or verify the cited external theorems.

Project-owned verification material is distributed under Apache License 2.0. The archive includes LICENSE and NOTICE at its root.
