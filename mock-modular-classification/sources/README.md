# Inputs to the classification

The [paper](../output/pdf/mock-modular-classification.pdf) gives the complete bibliography and the statement numbers at each use. This guide identifies the parts of the cited works used in the arguments. The comparison with earlier work was targeted. The external theorems are taken as inputs.

## The questions and the CM case

[Ono, Problem 1](https://uva.theopenscholar.com/files/ken-ono/files/110.pdf) and [Guerzhoy, Kent and Ono, p. 3](https://uva.theopenscholar.com/files/ken-ono/files/125.pdf) ask about good lifts of a single newform. [Ehlen, Li and Schwagenscheidt](https://doi.org/10.1515/crelle-2024-0036) formulate Conjecture 1.5 for more general shadows. We treat scalar nonpositive integral weights with cuspidal shadow.

For the CM direction we use their Theorem 1.1, Corollary 1.2 and Proposition 2.6. The Stokes identity used in Section 6 appears on p. 138 in Section 2.1 of the journal article and as equation (2.6) in [arXiv v2](https://arxiv.org/abs/2210.07341v2).

## Proof dependencies

| Sections | Input and use |
| --- | --- |
| 2–3 | [Kazalicki and Scholl, Theorem 5.1](https://arxiv.org/abs/1301.5876v2) and [Candelori, Sections 2, 5 and 6](https://bpb-us-e1.wpmucdn.com/s.wayne.edu/dist/4/26/files/2018/09/HWMF-Final-1izyvzl.pdf) give the cusp conventions and cohomological comparison. [Scholl, Theorems 1.2.1 and 1.2.4](https://www.dpmms.cam.ac.uk/~ajs1005/preprints/mf.pdf) supply the realizations for newforms. |
| 3 and 5 | For the oldform decomposition and identification of the primitive label across levels, see [Stein, Theorem 9.4](https://wstein.org/msri06/refs/stein-book-on-modular-forms.pdf) and [Diamond and Im, Remarks 6.3.3–6.3.4](https://wstein.org/msri06/stein/Diamond-Im-Modular_forms_and_modular_curves.pdf). We used these formulations of [Li's theorem](https://doi.org/10.1007/BF01344466) and consulted the bibliographic record for the original. |
| 3–4 | [OpenAI, December 11, 2026](https://github.com/openai/math/blob/main/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/paper.pdf), Theorem 7.3 and Section 8.1, supplies the period orbit theorem and the presentation requirements. The full statement lies outside the [Lean Comparator scope](https://github.com/openai/math/blob/main/lean/docs/382.md#scope). [Loeffler, Sections 2 and 3](https://arxiv.org/abs/1411.1789v2) gives the image results used at 2. |
| 6–7 | [Beilinson, Theorem 3.6](https://arxiv.org/abs/1102.1294v5) enters the comparison across weights. [Serre, Theorem 15](https://www.numdam.org/articles/10.1007/BF02698692/) supplies the prime estimate for the density argument. |
| 8 | [Wang, Yi and Zhang, Theorem 1.1 and Lemma 2.1](https://hexagonmath.org/2612.01203v1) give the denominator results used for Theorem 5 and Corollary 6. Theorem 5 does not require the period orbit theorem. |
| 9 | [The dimension of periods and semialgebraic volumes](../../period-dimension/output/pdf/period-dimension.pdf), December 13, 2026, Sections 3, 5 and 7.1, supplies the lower-dimensional comparison and independence of the two critical values. [Brown, Section 6](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/2120-01.pdf) identifies the holomorphic column. [Brown and Hain, Definition 1.5 and Theorem 1.7](https://arxiv.org/abs/1708.00652v2) give the determinant used to recover the other column. |
