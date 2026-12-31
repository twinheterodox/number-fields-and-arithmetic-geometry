# Scope of the mathematical review

An independent AI reviewer examined the research notes dated 30 December 2026 before the manuscript was drafted. The review covered the arithmetic and examples, ordinary transfer and actual multiplicities, exclusion of proper inducing groups, the central extension, twisted comparison, the nine local tests and the implication for the splitting field.

The reviewer proposed three refinements incorporated in this draft.

- Apply the central extension to both proper groups. One nonzero coefficient then determines the other seven by integrality.
- Treat all linear factors first and check the remaining seven diagrams directly.
- Compare one prescribed representation at a time to follow it through every intermediate field.

The independent calculations reproduced the arithmetic, root data and multiplicity identities. They do not count global cusp forms. The review took the external trace formulas and weighted fundamental lemma as inputs. It did not independently establish the geometric argument in the recent weighted-lemma preprint.

This review covered the research arguments. The present manuscript and its exposition have yet to receive an independent final review. The subsequent [Lean formalization](https://github.com/twinheterodox/number-fields-and-arithmetic-geometry/blob/d79551ceaef8e23af68a59397ceab98392863423/e8-multiplicities/lean/README.md) verifies conditional reductions of §2.1 and Theorems 1 and 2. Realizing the arithmetic, local and spectral data in the paper’s setting remains outside Lean. The paper leaves the vanishing of the common excess open.
