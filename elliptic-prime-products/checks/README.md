# Checking the two curves in the opening example

Run from the paper directory or the root of the extracted archive.

```sh
python3 -m pip install python-flint==0.9.0
python3 checks/verify.py
python3 checks/bands.py
```

For the first program the reference output is [expected.txt](expected.txt). To obtain the 1,161 ordered samples for the plot, add `--data samples.txt`. Each row gives the integer cutoff followed by the two ratios in the order $d=1,5$. The plot connects samples at primes between the stated endpoints. The products use **all** good primes up to each cutoff. The interval was selected by searching.

The first sample above one occurs at $1{,}656{,}841$ for $E_1$ and $1{,}663{,}873$ for $E_5$. The program checks each ratio against one by interval arithmetic through its first crossing. Between primes the product is constant and the prediction is nondecreasing, so no earlier upward crossing in this interval can escape the check.

## Mathematical inputs

For $E_d:y^2=x^3-d^2x$ the external conductor data are [Cremona classes 32a and 800a](https://github.com/JohnCremona/ecdata/blob/master/allcurves/allcurves.00000-09999), models 32a2 and 800a1. At 2 both curves have additive reduction. The twist also has additive reduction at 5. We take modularity, the newform functional equation, the Hasse bound and the standard quadratic twist formula as inputs.

[Martin and Ono, Theorems 1–3](https://doi.org/10.1090/S0002-9939-97-03928-2) give the level 32 form for the 2-isogenous model. The program multiplies the two theta series for $\eta(4z)^2\eta(8z)^2$ using integers and twists by the quadratic character modulo 5. See [Lee's calculation](https://seewoo5.github.io/jekyll/update/2025/10/02/explicit-modularity.html) for this expansion. The script checks every coefficient through index 997 by direct point counting at good primes and the Euler recurrences. At higher primes the calculation relies on the form identity.

## Error bounds

The script uses 240-bit Arb balls through python-flint. It checks the root number by splitting the completed Mellin integral at 1 and 2. Exactly one candidate sign is compatible with both evaluations. For $c=2\pi/\sqrt{N}$, $f=bc$ and $K=480$, the discarded tail in the half integral is bounded by

$$
\sum_{n>K}|a_n/n|e^{-fn}\le 2e^{-f(K+1)}/(1-e^{-f}).
$$

This follows from $|a_n|\le\sqrt n\,\tau(n)\le 2n$. For the derivative use $E_1(z)\le e^{-z}/z$ and $c(K+1)>1$. Strict positivity certifies the indicated central orders. The product numerators and denominators are exact integers within each block. The script checks the entire ball against each rounding interval and the two endpoint inequalities.

This computation is independent of the theorem on zeros. Computation at these cutoffs cannot establish recurrence at unbounded cutoffs or locate the simultaneous recovery windows of Theorem 2.

## Direct test of the recovery example

The [second transcript](bands-expected.txt) checks the two bands for 5 and the unsuccessful band for 3 at the same selected scale and width. The program uses trial division, then counts square roots of each residue and visits every possible affine first coordinate for all 1,526 primes in the three bands. It adds the point at infinity, forms exact integer products and uses Arb to certify the cutoff floors, the displayed decimals and the rounded traces. It does not read the modular coefficients or call the first program. The example at 3 illustrates why the choice of scale matters. Its true trace vanishes, so at a scale and width supplied by Theorem 2 the rounded answer would be zero.

Project-owned code and documentation are distributed under the Apache License 2.0 in `LICENSE`. Dependencies retain their own licenses.
