# Exact checks for the mock modular form classification

From the paper directory run `python3 checks/verify.py`. From this directory run `python3 verify.py`. The [program](verify.py) uses Python 3 and SymPy, tested with SymPy 1.14.0. Compare the output with [expected.txt](expected.txt). All inputs are generated in the program.

| Part of the proof | Calculation |
| --- | --- |
| Section 2 | Check the change of variable in the Taylor polynomial through degree 18, the highest coefficient in Bol's identity and the two derivative identities. |
| Sections 3, 4 and 9 | Use a symbolic two-by-two comparison matrix. Check the change in the slope under a shear and recover the second column in six pairs of bases. |
| Sections 5 and 8 | Test every character modulo 3, 4, 5, 7, 9 and 10 using exact cyclotomic arithmetic. Verify that projection to one residue class on the mock side selects the opposite residue on the shadow side. |
| Sections 1 and 7 | Compute Ramanujan's coefficients from the product for $\Delta$ through index 480. Check the two projections modulo 3 and multiplicativity for a sum of dilations and twists. |

These calculations test normalizations and identities at the indicated inputs. The transcendence statements require the arguments and external results cited in the paper.

The project-owned verification code and reference output are distributed under the [Apache License, Version 2.0](../LICENSE).
