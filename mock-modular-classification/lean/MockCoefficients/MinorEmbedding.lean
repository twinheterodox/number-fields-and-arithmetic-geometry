module

public import MockCoefficients.MinorValuation
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Minors
open Finset Function Matrix Module
open scoped Classical

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] [NumberField K]

theorem large_embedding {x : K} (hx : IsIntegral ℤ x) (hn : x ≠ 0) :
    ∃ σ : K →+* ℂ, 1 ≤ ‖σ x‖ := by
  by_contra! h
  obtain ⟨n,hp,he⟩ := NumberField.Embeddings.pow_eq_one_of_norm_le_one K ℂ hn hx
    (fun σ => (h σ).le)
  let σ : K →+* ℂ := (IsAlgClosed.lift (R := ℚ)).toRingHom
  have ht : ‖σ x‖ ^ n < 1 := pow_lt_one₀ (norm_nonneg _) (h σ) hp.ne'
  rw [← norm_pow,← map_pow,he,map_one,norm_one] at ht
  exact lt_irrefl _ ht

theorem Approximated.lower {M : Matrix I I K} {D q e k : ℕ}
    (h : Approximated M D q e k) (hD : 0 < D) (hq : 0 < q) (hn : M.det ≠ 0) :
    ∃ σ : K →+* ℂ, (q:ℝ)^(e*k) ≤ (D:ℝ)^(Fintype.card I) * ‖σ M.det‖ := by
  have h₁ : (D:K) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have h₂ : (q:K) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  obtain ⟨σ,hσ⟩ := large_embedding (h.integral hq)
    (div_ne_zero (mul_ne_zero (pow_ne_zero _ h₁) hn) (pow_ne_zero _ h₂))
  simp only [map_div₀,map_mul,map_pow,map_natCast,norm_div,norm_mul,norm_pow,
    Complex.norm_natCast] at hσ
  exact ⟨σ,(one_le_div (by positivity)).mp hσ⟩

end Minors
end MockCoefficients
