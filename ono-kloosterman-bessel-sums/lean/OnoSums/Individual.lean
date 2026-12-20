module

public import OnoSums.LinearTest

@[expose] public section
noncomputable section
namespace OnoSums.PlaneData

variable {I J : Type} [Fintype I] [Fintype J] (d : PlaneData I)

def weights (m n : ℕ+) (i : I) := d.u n i * d.nu m i

def constantTerm (b : I → A) (m n : ℕ+) :=
  d.H m n + ∑ i, d.u n i * (b i * d.nu m i - d.mu m i)

variable {d} {a : Fourier} {p : WeightLevel} (h : d.Comparison a p)
  {x : J → ℂ} {V : I → J → A} {b : I → A}

include h

theorem modified_row (hs : ∀ i, d.slope i = (b i : ℂ) + row (V i) x) (m n : ℕ+) :
    a p .modified m n =
    (d.constantTerm b m n : ℂ) + row (combine (d.weights m n) V) x := by
  rw [h.coefficients,row_combine]
  simp only [offset,cusp,constantTerm,IntermediateField.coe_add,IntermediateField.coe_sum,
    IntermediateField.coe_mul,sub_eq_add_neg,IntermediateField.coe_neg,add_assoc]
  unfold row
  rw [← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [correction h,hs,weights,IntermediateField.coe_mul]
  unfold row
  ring

theorem ordinary_row (ht : ∀ i, d.t i = row (V i) x) (m n : ℕ+) :
    a p .ordinary m n = row (combine (fun i => -d.weights m n i) V) x := by
  rw [h.coefficients,row_combine]
  simp only [offset,cusp,IntermediateField.coe_zero,zero_add,weights]
  unfold row
  apply Finset.sum_congr rfl
  intro i _
  rw [positive_column h,ht,IntermediateField.coe_neg,IntermediateField.coe_mul]
  unfold row
  ring

/-- The entries of this test contain only algebraic numbers. The common
nonzero factor b_mn does not affect vanishing. -/
theorem finite_test (hf : expansion a) (hs : ∀ i, d.slope i = (b i : ℂ) + row (V i) x)
    (hi : AlgebraicIndependent piField x) (m n : ℕ+) :
    series .modified p m n = 0 ↔
      d.constantTerm b m n = 0 ∧ ∀ j, combine (d.weights m n) V j = 0 := by
  rw [← affine_zero hi,← modified_row h hs,hf p .modified m n m.prop n.prop]
  simp [diagonal,Real.pi_ne_zero]
  exact fun hzero => ((Complex.ofReal_ne_zero.mp (factor_ne p (m := m) (n := n) m.prop n.prop)) hzero).elim

theorem fonseca (ht : ∀ i, d.t i = row (V i) x) (hi : AlgebraicIndependent piField x)
    (m n : ℕ+) (hne : a p .ordinary m n ≠ 0) :
    Transcendental piField (a p .ordinary m n) := by
  rw [ordinary_row h ht] at hne ⊢
  by_cases hb : ∀ j, combine (fun i => -d.weights m n i) V j = 0
  · exact (hne (by simp [row,hb])).elim
  push Not at hb
  obtain ⟨j,hj⟩ := hb
  exact row_trans hi hj

theorem diagonal_sum (hf : expansion a) (ht : ∀ i, d.t i = row (V i) x)
    (hi : AlgebraicIndependent piField x) (B : Systems WeightLevel)
    (hr : realization a B) (ho : orbit B) (m : ℕ+) :
    series .ordinary p m m ≠ 0 ∧ Transcendental (joint a) (series .ordinary p m m : ℂ) := by
  have hz : series .ordinary p m m ≠ 0 := by
    intro he
    have hn : a p .ordinary m m = 1 := by
      rw [hf p .ordinary m m m.prop m.prop,he]
      simp [diagonal]
    have ha := fonseca h ht hi m m (by simp [hn])
    rw [hn] at ha
    exact ha isAlgebraic_one
  exact ⟨hz,nonzero_sums a B hr ho hf _ p m.prop m.prop hz⟩

end OnoSums.PlaneData
