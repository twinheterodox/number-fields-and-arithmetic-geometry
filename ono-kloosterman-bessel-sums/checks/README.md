# Checking the identities and the two numerical sums

Run the [checker](verify.py) from the paper directory with assertions enabled. The program generates all its inputs locally. It was tested with Python 3, SymPy 1.14.0 and mpmath 1.3.0.

~~~sh
python3 -m pip install sympy==1.14.0 mpmath==1.3.0
python3 checks/verify.py > observed.txt
cmp checks/expected.txt observed.txt
~~~

The [reference output](expected.txt) records the following checks.

| Sections | What the program tests |
| --- | --- |
| 1 and 3 | Unit reductions, inverse translation at moduli divisible by four and bounds for the tail |
| 5 and 6 | Involutions, both twist signs, 18,102 reindexings including 8,400 changed indices, and 846 quadratic Fourier filter permutations |
| 5 | First-column recovery for 64 patterns of oldform blocks and the level-two Gram calculation for Ramanujan's form |
| 6 | Endpoint interpolation through degree 24 |
| 4 and 8 | The expansions of $j$ and Brown's $\Delta'$, the arithmetic in equation (12) and a comparison with direct Kloosterman summation through modulus 144 |

The last comparison uses ordinary multiprecision arithmetic. The program estimates the tail from the Bessel series. The general proofs and the finite test of Section 9 are in the paper. The program checks particular identities and examples and does not implement that general decision procedure.

The [Apache License, Version 2.0](../LICENSE) covers the project-owned code and output. Python, SymPy and mpmath retain their own licenses.
