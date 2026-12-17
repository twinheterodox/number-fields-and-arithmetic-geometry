module

public import MockCoefficients.ComplexExtension
public import MockCoefficients.ConjugateDisk
public import MockCoefficients.MinorMass
public import MockCoefficients.DepletedSeries

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Minors
open Finset Function Matrix Module
open scoped Classical

open UpperHalfPlane Jet Arithmetic Arcs Coordinates
variable {K : Type} [Field K] {w d M r q : ℕ} {F G : ℂ → ℂ} {ρ : ℂ}

theorem unit_parameter (w : ℝ) (hw : 0 < w) (hρ : 0 < ‖ρ‖) (hl : ‖ρ‖ < 1) :
    ∃ z : ℍ, Periodic.qParam w z = ρ := by
  have he : 0 < (Periodic.invQParam w ρ).im := by
    rw [Periodic.im_invQParam]
    exact mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos (neg_lt_zero.mpr hw)
      (by positivity)) (Real.log_neg hρ hl)
  exact ⟨⟨_,he⟩,Periodic.qParam_right_inv hw.ne' (norm_pos_iff.mp hρ)⟩

theorem conjugate_sum (h : Maass M r F G) (c : CuspData w d F G)
    (σ : ℂ ≃+* ℂ) (hρ : 0 < ‖ρ‖) (hl : ‖ρ‖ < 1) :
    Summable (fun n => σ (multiplied w d r F G n) * ρ ^ n) := by
  have hw : 0 < w := by exact_mod_cast c.width
  have : NeZero w := ⟨hw.ne'⟩
  have : NeZero (w*M) := ⟨(mul_pos hw h.level).ne'⟩
  obtain ⟨z,rfl⟩ := unit_parameter w c.width hρ hl
  have he : FourierAt w d (bol r F) (multiplied w d r F G) := by
    unfold multiplied
    simpa only [Complex.ofReal_natCast] using c.bol_series h.toWithShadow
  exact conjugate_coeffs h.level (bol_weak (raise_level h hw)) he σ z

theorem conjugate_inverse (σ : ℂ ≃+* ℂ) (a : ℕ → ℂ) (n : ℕ) :
    ‖σ (inverseBolCoeff w d 0 (deplete d q a) n)‖ ≤ ‖σ (a n)‖ * w := by
  have h := inverseBolCoeff_norm w d 0 (fun n => σ (a n)) n
  simp only [inverseBolCoeff,zero_add,pow_one,Complex.ofReal_natCast,Complex.norm_natCast] at h
  simp only [inverseBolCoeff,deplete]
  split
  · simp
    positivity
  · simpa only [zero_add,pow_one,Complex.ofReal_natCast,map_mul,map_div₀,map_sub,
      map_natCast] using h

theorem primitive_disk [Countable K] {σ : K →+* ℂ} {f : PowerSeries K}
    (h : Maass M r F G) (c : CuspData w d F G)
    (hf : ∀ n, σ (PowerSeries.coeff n f) =
      inverseBolCoeff w d 0 (deplete d q (multiplied w d r F G)) n)
    (τ : K →+* ℂ) (hρ : 0 < ‖ρ‖) (hl : ‖ρ‖ < 1) : Summable (size τ ρ f) := by
  obtain ⟨φ,hφ⟩ := complex_extension σ τ
  have h' := (conjugate_sum h c φ hρ hl).norm.mul_right (w:ℝ)
  refine h'.of_nonneg_of_le (size_nonneg _ _ _) ?_
  intro n
  rw [size,← hφ,hf,norm_mul,norm_mul,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (conjugate_inverse φ _ n) (norm_nonneg _)

end Minors
end MockCoefficients
