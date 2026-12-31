# Finite checks for When a rational integrand costs one more variable

From the extracted verification archive or the paper directory, run

~~~sh
python3 -IB checks/verify.py > observed.txt
diff -u checks/expected.txt observed.txt
~~~

Python 3.10 or later suffices, with the standard library and assertions enabled. The program takes no network or random inputs. It computes the transcript before any comparison with the saved results.

## Elliptic integrals and the genus examples

The script `verify.py` counts the points of the curve at five, checks the discriminant and verifies the two examples in the text. It also constructs 300 sample parameters by the Chinese remainder theorem, one family of each size from 1 to 24, and checks the required congruences, valuations and good reduction conditions.

For a = 3, 93 and 98 it checks the change of variables after squaring and clearing denominators. Evaluation at fourteen integers suffices for the polynomial identity in u of degree at most twelve. The signs on the real interval are fixed in the paper.

The program encloses √a Ωₐ by two methods, using rational endpoints.

1. In the integral of the bounded height write A = u² + (1 − u)² and B = (a − 1)u² + a(1 − u)². Expand each inverse square root in powers of 1 − A and 1 − B/a. Both arguments lie between 0 and 3/5. Integrate the product of the truncated polynomials exactly. Since the coefficients of each inverse square root series are at most one, the two omitted strips together cost at most 25(3/5)ᴺ for N terms.
2. In the original integral expand (1 − x/a) to the power −1/2. The arcsine moments give the series π Σ binom(2j,j)²/(16a)ʲ for j ≥ 0. Use the geometric tail bound and rational bounds on π from Machin's formula.

The two intervals intersect and the smallest interval containing both has width below 10⁻²⁹ in each case. The transcript reports the first twenty decimal places of the unscaled areas by truncation.

## Integrating the rational function for πΩ

Write D = AB with a = 3 and Q = (1 − v)² + Dv². The rational formula on page 3 integrates 4/Q over the unit square. Since 3/5 ≤ D ≤ 3, completing the square gives Q ≥ D/(1+D) ≥ 3/8. The maximum in v is at an endpoint and is at most 3.

The program integrates the first N = 384 terms of the geometric series in 1 − Q/3. The pointwise remainder is at most (32/3)(7/8)ᴺ. To integrate the partial sum, it expands in powers of Q and sums the binomial coefficients of each power. With Mₖ the integral of Qᵏ over the square, the result is

$$
\frac{4}{3}\sum_{k=0}^{N-1}\binom N{k+1}(-3)^{-k}M_k,\qquad
M_k=\sum_{j=0}^k\binom kj
\frac{(2j)!(2k-2j)!}{(2k+1)!}\int_0^1D(u)^j\,du .
$$

The factorials come from integrating v²ʲ(1 − v)²⁽ᵏ⁻ʲ⁾. All polynomial moments and sums use exact arithmetic. This enclosure of width below 10⁻²¹ intersects the one for π times the original area. The comparison uses squares to remove √3. The displayed digits must agree at both ends of the rational integral enclosure.

## Ramanujan's form

The file `critical.py` adapts the [earlier interval calculation](https://github.com/twinheterodox/number-fields-and-arithmetic-geometry/blob/main/period-dimension/checks/interval_check.py) for the critical values. It uses integer and rational arithmetic for the enclosures, with decimal and floating point conversions only for display.

It tests the period polynomials and all eleven Mellin and elliptic integral normalizations. The two evaluations use the Fourier series split at y = 1 and the elliptic series split at t = 1/2. Compare the [NIST series at zero](https://dlmf.nist.gov/19.5) and [at one](https://dlmf.nist.gov/19.12). Each pair of enclosures overlaps with combined relative width less than 10⁻⁶⁵. The script checks the ratios within each parity as well.

These calculations do not verify the comparison or orbit theorems, the genus lower bounds or the algebraic independence results. No formal verification is claimed.

Project-owned programs, documentation and outputs are covered by the Apache License, Version 2.0. The archive includes the full LICENSE and the repository NOTICE. External sources retain their own terms.
