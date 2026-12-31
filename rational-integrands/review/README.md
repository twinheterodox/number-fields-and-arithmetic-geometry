# Review scope

An independent AI audit of the 12-page draft of 31 December 2026 found no substantive mathematical gap. It covered the mathematics and exposition, checked applicability of the external period orbit theorem and independently reproduced the numerical examples. It did not audit the proof of that external theorem.

The same reviewer examined the mathematics and exposition of the revised 16-page draft on 31 December 2026 and found no substantive gap. The reviewer had proposed the extensions to Theorems 3 and 8 and the positive-genus argument leading to Theorem 10 during the first audit. The follow-up therefore represents one reviewer's assessment across both drafts.

After that review, §4 was clarified to require explicitly that the smooth projective model $X$ in the definition of $E_q^0$ have dimension $q$. This is the dimension used in the weight argument of Lemma 5.

The earlier review and conditional formalization of [The dimension of periods and semialgebraic volumes](../../period-dimension/) apply to that work. Neither covers the rational-integrand argument, the new genus invariant, or the stronger coefficient field in the present manuscript.

The subsequent [Lean formalization](https://github.com/twinheterodox/number-fields-and-arithmetic-geometry/blob/e3d15ab4edc7b7b62becd394ff3a61c64e968453/rational-integrands/lean/README.md) checks conditional reductions of Theorems 1, 2 and 10 and the scaled critical values of Theorem 3. The geometric and arithmetic realizations and the stated comparison, weight, normalization and integral inputs remain external. The guide lists the exclusions. The earlier reviews predate this Lean work.

The positive-genus argument in §4.3 uses composition of endomorphisms to rule out two independent projective factors in the same simple constituent. Theorem 10 uses the smallest ideal projecting onto each factor to select a single volume before the inputs are specified. The external period orbit theorem is stated in §2.1. The verification programs check finite examples and normalizations.
