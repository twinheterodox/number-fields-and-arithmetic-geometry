# Review scope

## Independent review

A separate AI auditor checked the mathematics and exposition of the 12-page draft of 20 December 2026. The audit found no gap in the main proofs. Its independent calculation reproduced all 2,322 plotted ratios and all three band examples, including the failed recovery at 3. The auditor checked the cited theorem statements and took their proofs as external inputs.

## Changes after review

- Section 1.3 now compares the nonzero step for $E_1$ at 5 with the zero step for $E_5$. Section 6 explains the persistence of a possible peak using the sparsity of primes.
- The auditor observed that retaining the logarithmic denominator in (18) improves the recovery range and suggested averaging over centers. Section 4.2 incorporates both observations. Allowing the truncation height to depend on $M$ also gives Theorem 2 for every growing $M$ with $M^3\log\log\log X=o(\log\log X)$.
- The numerical check now certifies the first upward crossing of each plotted ratio. The source notes record the original 1965 paper.

The revised proof, including the wider range and the common offset and width across centers, has been checked locally. The independent audit covered the earlier draft.

## Local checks

- Checked the sign and constant in the explicit formula by direct Laplace transformation as well as comparison with the integrated formula. Traced the prime-square correction and the bad factors separately.
- Rechecked the weighted phase count, the uniformity of the local mean square estimates, the common set of shifts, the reflected jumps and the summation over disjoint bands. The exceptional proportions are uniform in the center. Averaging over the offset and width after separating the centers gives a common pair.
- Checked the passage to high moments of the actual ratios against the pointwise height bound. The restriction on the moment exponent belongs to this argument.
- Recomputed the opening example from modular coefficients using Arb. The second program independently counts points throughout the three illustrative bands. These are finite checks. Neither program purports to verify the existence proofs.
- Reviewed the rendered pages and checked the internal PDF link destinations. The builder compares two clean PDF builds, compares two archives and replays the extracted checks.

The [source notes](../sources/README.md) identify the external theorems used in the proof. We checked the statements of OpenAI's zero and rank theorems against the normalization used here. The search was targeted and cannot establish priority.
