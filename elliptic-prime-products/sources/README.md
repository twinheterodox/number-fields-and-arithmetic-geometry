# Sources and dependencies

The bibliography in the [paper](../output/pdf/elliptic-prime-products.pdf) gives the numbered references. These notes specify the roles of the main sources and the limits of the comparison.

## The prime product

- [Birch and Swinnerton-Dyer, Notes on elliptic curves II](https://doi.org/10.1515/crll.1965.218.79), pp. 79–81. We checked the [original scan](https://virtualmath1.stanford.edu/~conrad/BSDseminar/refs/BSDorigin.pdf#page=2). Formula (1.2) and conjecture (A) include all primes. Immediately after (A) the authors describe oscillations that made their constant hard to estimate. They discuss exceptional factors on pp. 80–81. We omit the bad primes, changing the constant by a finite factor.
- Goldfeld, *Sur les produits partiels eulériens attachés aux courbes elliptiques*, C. R. Acad. Sci. Paris 294 (1982), 471–474. The original was inaccessible. The constant and the direction of the implication were checked in [Conrad, Theorem 1.1](https://kconrad.math.uconn.edu/articles/eulerprod.pdf) and [Sheth, Theorem 1.3](https://arxiv.org/abs/2312.05236v4). Conrad uses the reciprocal convention. The constant here omits the bad factors.
- [Kuo and Murty](https://doi.org/10.4153/CJM-2005-014-0), p. 332 and §4. They distinguish the running coefficient from an auxiliary remainder. Their Theorem 4 assumes the original asymptotic and concerns eventual monotonicity of the latter. We locate the running coefficient on both sides of a prescribed constant.
- [Sheth, Theorem B and §3](https://arxiv.org/abs/2312.05236v4), 15 January 2026 preprint version of [IMRN rnaf214](https://doi.org/10.1093/imrn/rnaf214). The conclusion concerns convergence off a set of finite logarithmic measure. The paper here specifies excursions that are consistent with convergence everywhere.

## Analytic inputs and antecedents

- [Breuil, Conrad, Diamond and Taylor, Theorem A](https://math.stanford.edu/~conrad/papers/tswfinal.pdf) supplies modularity. The standard completion and functional equation are used throughout.
- [Kaneko and Thorner, Theorem 2.5](https://doi.org/10.5802/aif.3698), published version. Only one fixed unitary newform paired with its dual is needed. The fixed exceptional term can be absorbed into the error. This gives the precision required for the contribution of squares.
- [Suzuki, §3.1 and Theorem 4.1](https://arxiv.org/abs/2209.12832v2) gives the integrated explicit formula in a general setting. The manuscript derives the differentiated formula by matching Laplace transforms.
- [Littlewood's argument as presented by Titichetrakun, §3](https://www.math.ubc.ca/~gerg/teaching/613-Winter2011/OscillationErrorTerms.pdf) motivates the two sides of a translation. The historical attribution was checked using [Martin et al., entry 14](https://arxiv.org/abs/2309.08729v3).
- [Kaczorowski and Ramaré, Theorem 1(d,e)](https://doi.org/10.4064/aa106-3-6) treats Stepanov almost periodicity of explicit-formula errors and mentions elliptic curves. [Akbary, Ng and Shahabi](https://doi.org/10.1093/qmath/hat059) develop limiting distributions via mean square approximation. These are antecedents of the recurrence and distribution arguments. Neither frequency independence nor pair correlation is assumed here.

## External theorems and numerical inputs

[OpenAI's elliptic RH paper](https://github.com/openai/math/blob/main/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/paper.pdf), Theorem 1.1, places all zeros of the completed elliptic curve $L$-function on the line $\Re s=1$. Its Lemma 11.13 proof also contains the integrated formula. [The rank paper](https://github.com/openai/math/blob/main/preprints/On-the-Birch-and-Swinnerton-Dyer-Conjecture-for-elliptic-curves-over-Q-December-19-2026/paper.pdf), Theorem 1.1, identifies analytic and algebraic ranks. The [release's formalization notes](https://github.com/openai/math/blob/main/lean/docs/386.md) report elliptic RH within the rank argument. The extension to higher symmetric powers is outside the stated formalization and is unnecessary here. No independent verification of the upstream proofs or Lean builds was performed.

[Martin and Ono, Theorems 1–3](https://uva.theopenscholar.com/files/ken-ono/files/026_8.pdf) and [Cremona's database](https://github.com/JohnCremona/ecdata/blob/master/allcurves/allcurves.00000-09999) identify the modular form and conductors in the opening figure. See [the calculation notes](../checks/README.md) for the theta identities and the independent direct counts in the band example.
