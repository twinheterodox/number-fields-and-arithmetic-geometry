module

public import OnoSums.Central
public import OnoSums.Sums
public import OnoSums.Estimates

@[expose] public section
noncomputable section
namespace OnoSums

open IntermediateField Real

/-- Single-valued period realization. Only Fonseca's inclusion from
Fourier coefficients into the field of the matrix entries is needed. -/
def realization (a : Fourier) (B : Systems WeightLevel) :=
  ∀ i, field a i ≤ svField B i

theorem factor_mem (p : WeightLevel) (m n : ℕ) : (factor p m n : ℂ) ∈ A := by
  have h : ((√((n:ℝ)/m) : ℝ) : ℂ) ∈ A := by
    apply mem_algebraicClosure_iff.mpr
    apply IsAlgebraic.of_pow (by decide : 0 < 2)
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by positivity),Complex.ofReal_div,
      Complex.ofReal_natCast,Complex.ofReal_natCast]
    apply mem_algebraicClosure_iff.mp
    exact A.div_mem (A.natCast_mem n) (A.natCast_mem m)
  rw [factor,Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_pow,Complex.ofReal_neg,Complex.ofReal_one]
  refine A.mul_mem (A.mul_mem (by simp) (A.toSubalgebra.pow_mem (A.neg_mem A.one_mem) (p.k/2))) ?_
  exact A.toSubalgebra.pow_mem h (p.k-1)

theorem factor_ne (p : WeightLevel) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (factor p m n : ℂ) ≠ 0 := by
  apply Complex.ofReal_ne_zero.mpr
  unfold factor
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num)))
    (pow_ne_zero _ (by positivity))

theorem separation_pi (a : Fourier) (B : Systems WeightLevel)
    (hr : realization a B) (ho : orbit B) : Transcendental (joint a) (π:ℂ) :=
  central_subfield B ho (field a) hr

theorem nonzero_sums (a : Fourier) (B : Systems WeightLevel) (hr : realization a B)
    (ho : orbit B) (hf : expansion a) (s : Sign) (p : WeightLevel)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hs : series s p m n ≠ 0) :
    Transcendental (joint a) (series s p m n : ℂ) := by
  have hmem : a p s m n ∈ field a p :=
    IntermediateField.subset_adjoin A _ ⟨s,m,n,hm,hn,rfl⟩
  have ha : a p s m n ∈ joint a := le_iSup (field a) p hmem
  have hb : (factor p m n : ℂ) ∈ joint a :=
    (joint a).algebraMap_mem ⟨_,factor_mem p m n⟩
  have hd : diagonal s m n ∈ joint a := by
    cases s
    · exact (joint a).zero_mem
    · by_cases h : m = n <;> simp [diagonal,h]
  exact separation ((joint a).restrictScalars ℚ) _ _ _ _ hb (factor_ne p hm hn)
    ha hd (separation_pi a B hr ho) (hf p s m n hm hn) (Complex.ofReal_ne_zero.mpr hs)

end OnoSums
