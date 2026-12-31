module

public import Multiplicity.Family
public import Multiplicity.First

@[expose] public section
noncomputable section
namespace Multiplicity

/-- Section 2.1. Arbitrarily many admissible marks and an equivariant
ray sum killing global units, with full inertia in each coordinate. -/
theorem marked_family {n h : ℕ} (a : Supply n h) (k : ℕ) :
    ∃ f : Marks k, a.realizes f := by
  exact a.choose k

/-- Theorem 1 for k + 1 marks. The same integer works for all tuples. -/
theorem tenfold_gap {k : ℕ} {m : Labels k → ℕ} {f : Marks k}
    (o : Ordinary m) (c : Comparisons o) (a : Induction f o) :
    ∃ s : ℕ, law m s ∧ (∑ x, m x = 9 ^ k * (1 + 9 * s)) ∧
      ((s = 0 ∧ ∑ x, m x = 9 ^ k) ∨
      (0 < s ∧ 10 * 9 ^ k ≤ ∑ x, m x ∧ ∀ x, 0 < m x)) := by
  have hl := from_comparisons c (witness a)
  exact ⟨_, hl, law_mass hl, gap hl⟩

/-- Theorem 2 for both field degrees. The excess is read off at a tuple
whose sum is nonzero. The action at every degree is given in an eigenbasis. -/
theorem splitting_field {k : ℕ} {m : Labels k → ℕ} {f : Marks k}
    (o : Ordinary m) (c : Comparisons o) (a : Induction f o)
    (u : Tower f.n) (b : First m u) (s : Steps u) :
    law m (m sample) ∧
    (∀ i j : ℕ, i ∣ j → j ∣ f.n →
      (u.space i).dim ≤ (u.space j).fixed i ∧ m sample ≤ (u.space i).dim) ∧
    (0 < m sample → u.splitCusp) := by
  have hl := from_comparisons c (witness a)
  have hn : f.n = 133 ∨ f.n = 247 := f.allowed.imp And.left And.left
  have lower (i) (hi : i ∣ f.n) : m sample ≤ (u.space i).dim :=
    (b.lower hl).trans (monotone_dim hn s (one_dvd _) hi)
  exact ⟨hl, fun i _ hi hj => ⟨invariants hn s hi hj, lower i (hi.trans hj)⟩,
    fun hp => u.split (hp.trans_le (lower _ dvd_rfl))⟩

end Multiplicity
