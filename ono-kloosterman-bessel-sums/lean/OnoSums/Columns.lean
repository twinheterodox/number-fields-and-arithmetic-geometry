module

public import OnoSums.LocalData

@[expose] public section
noncomputable section
namespace OnoSums.PlaneData

open IntermediateField

variable {I : Type} [Fintype I] {a : Fourier} {p : WeightLevel}
  {d : PlaneData I} (h : d.Comparison a p)
include h

theorem positive_column (m : ℕ+) (i : I) :
    d.pos m i = -d.t i * (d.nu m i : ℂ) := by
  rw [h.bettiV,neg_mul_neg,mul_div_cancel₀ _ (h.scale i)]

theorem correction (m : ℕ+) (i : I) :
    d.corr m i = d.slope i * (d.nu m i : ℂ) - (d.mu m i : ℂ) := by
  rw [h.bettiV,mul_neg,← h.bettiU]
  ring

theorem first_read (s : Sign) (i : I) :
    ∃ j, d.param s i = d.param s j ∧ d.nu 1 j ≠ 0 := by
  obtain ⟨k,ht,hb,hq⟩ := h.first i
  by_contra! he
  apply hq
  apply Subtype.ext
  rw [h.petersson, pair, row, Finset.sum_eq_zero, neg_zero]
  · rfl
  intro j _
  by_cases hm : d.M k j = 0
  · simp [hm]
  obtain ⟨ht',hb'⟩ := h.orthogonal k j hm
  have hn := he j (by cases s; exact hb.trans hb'; exact ht.trans ht')
  rw [positive_column h,hn]
  simp

theorem columns_iff (s : Sign) (E : IntermediateField A ℂ) :
    (∀ i, d.cusp s 1 i ∈ E) ↔ ∀ i, d.param s i ∈ E := by
  constructor
  · intro hc i
    obtain ⟨j,hj,hn⟩ := first_read h s i
    rw [hj]
    have hn' : (d.nu 1 j : ℂ) ≠ 0 := fun e => hn (Subtype.ext e)
    specialize hc j
    cases s
    · change d.corr 1 j ∈ E at hc
      rw [correction h] at hc
      have e := E.add_mem hc (alg_mem E (d.mu 1 j))
      rw [sub_add_cancel] at e
      have f := E.div_mem e (alg_mem E (d.nu 1 j))
      rwa [mul_div_cancel_right₀ _ hn'] at f
    · change d.pos 1 j ∈ E at hc
      rw [positive_column h] at hc
      have e := E.div_mem hc (alg_mem E (d.nu 1 j))
      rw [mul_div_cancel_right₀ _ hn'] at e
      simpa [param] using E.neg_mem e
  · intro hp i
    cases s
    · change d.corr 1 i ∈ E
      rw [correction h]
      exact E.sub_mem (E.mul_mem (hp i) (alg_mem E _)) (alg_mem E _)
    · change d.pos 1 i ∈ E
      rw [positive_column h]
      exact E.mul_mem (E.neg_mem (hp i)) (alg_mem E _)

theorem read_first (s : Sign) (E : IntermediateField A ℂ)
    (ha : ∀ n : ℕ+, a p s (1:ℕ+) n ∈ E) (i : I) : d.param s i ∈ E := by
  apply (columns_iff h s E).mp _ i
  apply read_columns h.separate
  intro n
  have e := E.sub_mem (ha n) (alg_mem E (d.offset s 1 n))
  rw [h.coefficients s 1 n,add_sub_cancel_left] at e
  exact e

theorem all_rows (s : Sign) (E : IntermediateField A ℂ)
    (hp : ∀ i, d.param s i ∈ E) (m n : ℕ+) : a p s m n ∈ E := by
  rw [h.coefficients]
  apply E.add_mem (alg_mem E _) (row_mem _ _)
  intro i
  cases s
  · change d.corr m i ∈ E
    rw [correction h]
    exact E.sub_mem (E.mul_mem (hp i) (alg_mem E _)) (alg_mem E _)
  · change d.pos m i ∈ E
    rw [positive_column h]
    exact E.mul_mem (E.neg_mem (hp i)) (alg_mem E _)

end OnoSums.PlaneData
