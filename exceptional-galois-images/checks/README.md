# Finite checks for simultaneous adelic surjectivity

From the root of the extracted bundle, run with Python 3.10 or later.

~~~sh
python3 -IB checks/verify.py > observed.txt
diff -u checks/expected.txt observed.txt
~~~

Only the Python standard library is needed. Keep assertions enabled.

- **Frame multiplicity.** Model conjugation in the matrix block by shifts and signs on binary vectors. Central scalar choices cancel. On every matrix unit the sum of the conjugates, divided by the number of shifts and signs, is the projection onto the scalar matrices. The ranks before and after projection are checked in dimensions 7 and 248.
- **Radical determinants.** Construct both root systems in Euclidean coordinates. Solve in the simple basis over the rationals. For every proper standard parabolic, sum its radical roots and check positivity of the resulting height. This is a finite check on the nonzero weight used in the proof.
- **Why separation alone is insufficient.** For the split torus example in §7, check all twelve root values over the field of 101 elements. Compute the weights of the fifth exterior power by multiplying the fourteen factors for the adjoint weights. Before taking powers, the eigenvalue 1 has multiplicity 84. The zero weight accounts for 82 copies and the two opposite determinant weights supply the other two. These copies persist under every positive power, which may introduce further coincidences. No Galois specialization is assumed.
- **Tame exponents.** Check the arithmetic after restriction of a level-one character for sample primes and ramification indices. No assertion about the geometric source of the character is tested.
- **Separation.** Use the primes 2 and 3 as a model exceptional set. For each pair, discard information at repeated factors, then try erasing one more prime. Test the height inequalities when the remaining labels are consistent with equality of kernels. The rational check also reconstructs the ordered pair from the three ratios and checks the mixed integer bound. No asymptotic cutoff is imposed in this experiment.

These calculations are illustrative. They neither construct the Galois representations nor test the infinite product by sampling. The mathematical argument is in the paper.

The programs, instructions and expected output are distributed under the Apache License, Version 2.0, included in the bundle. The license covers project-owned material. External results retain their own terms.
