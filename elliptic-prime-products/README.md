# Simultaneous crossings of elliptic curve prime products

**twinheterodox**  
Prepared with Codex

[Read the paper](output/pdf/elliptic-prime-products.pdf) · [LaTeX](paper/elliptic-prime-products.tex) · [Verification archive](output/pdf/elliptic-prime-products-checks.zip) · [Review scope](review/README.md) · [Lean proofs and assumptions](https://github.com/twinheterodox/number-fields-and-arithmetic-geometry/tree/2cd01a2b180bc51207f46bc640e513178f282f5d/elliptic-prime-products/lean)

For each prime of good reduction, divide the number of points on a curve by the prime. Multiply the results up to a cutoff. Can this running product eventually stay above its predicted value?

**Any fixed finite collection of curves has arbitrarily late pairs of cutoffs at which all products lie below prediction and then all lie above it**. The ratio of the two cutoffs tends to one. The relative deviations have size $(\log\log\log x)/\log x$. The crossings need not take place at the same prime.

The same centers give an exact rounding rule. A product over distant primes recovers a local trace at a small prime and hence the point count there if reduction is good. Each trace can be read twice, from two disjoint bands.

**One width works at many scales.** Given a search bound $X$, let $M$ grow to infinity with

$$
M^3\log\log\log X=o(\log\log X).
$$

For all sufficiently large $X$, a single width works for every curve and every prime up to $M$ at $(\log X)^{1-o(1)}$ centers. All the bands are disjoint, even across centers. The same offset works for the crossings at these centers. The proof gives existence and leaves efficient search open.

We use [OpenAI’s theorem on the zeros of elliptic curve $L$-functions](https://github.com/openai/math/blob/main/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/paper.pdf). The [companion rank theorem](https://github.com/openai/math/blob/main/preprints/On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026/paper.pdf) identifies the analytic ranks with the Mordell–Weil ranks. We need no further assumptions about the zeros. The full pointwise asymptotic for the original product remains open in this analysis.

## Lean

The [Lean formalization](https://github.com/twinheterodox/number-fields-and-arithmetic-geometry/tree/2cd01a2b180bc51207f46bc640e513178f282f5d/elliptic-prime-products/lean) proves **Theorems 1, 2 and 10 and Proposition 7 conditionally**. It derives the quantitative crossings, trace recovery, translated product estimate and dyadic means from explicit local and analytic inputs. They include the zero data and kernel bound, integrated explicit formula, two prime number theorems and qualitative convergence outside an exceptional set. The guide explains where the inputs come from and which steps Lean checks. Supplying them for elliptic curves remains external.

Lean also proves the three finite estimates in Section 4. The [guide](lean/README.md) explains why every center used in the product ratios is positive and distinguishes the coefficient conditions at primes and their squares. The conductor comparison, frequency result, limiting law and numerical examples are outside the Lean selection.

## Reproduce

Run in a Python environment with TeX Live (including newtx, microtype and hyperref) and Poppler's `pdfinfo`. The recorded build used Python 3.14 and the versions below. Use a virtual environment so isolated Python subprocesses see the packages.

```sh
python3 -m pip install python-flint==0.9.0 reportlab==5.1.3
python3 tools/build_paper.py
```

The builder regenerates the figure from certified samples, compiles twice in clean directories, compares the two PDFs and archives, and runs both programs again after extraction. See the [build record](paper/build-record.json), [numerical checks](checks/README.md) and [source notes](sources/README.md).

Project-owned material, including the verification programs, is covered by the [Apache License 2.0](../LICENSE). Third-party dependencies retain their own licenses.
