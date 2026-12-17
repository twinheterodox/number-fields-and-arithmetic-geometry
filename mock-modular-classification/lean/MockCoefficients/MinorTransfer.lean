module

public import MockCoefficients.MinorTruncate
public import MockCoefficients.DepletedPeriods

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Minors
open Finset Function Matrix Module
open scoped Classical

open Arithmetic Jet
variable {w d q D X : ℕ} {a : ℕ → ℂ}

theorem inverse_clear (h : Denom.ClearsFull (integralNeg w d a) (integralPos w d a) X D)
    {n : ℕ} (hn : n ≤ X+d) :
    IsIntegral ℤ ((D:ℂ) * inverseBolCoeff w d 0 a n) := by
  rcases lt_trichotomy n d with hlt|rfl|hgt
  · have he := h.2 (d-n) (by omega)
    rwa [← first_coeff_neg w d a (Nat.sub_le d n),Nat.sub_sub_self hlt.le] at he
  · simp [inverseBolCoeff]
    exact isIntegral_zero
  · have he := h.1.2 (n-d) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
    rwa [← first_coeff_pos,Nat.sub_add_cancel hgt.le] at he

variable {K : Type} [Field K]

theorem cleared_primitive [NumberField K] (σ : K →+* ℂ)
    {f : PowerSeries K} (hf : ∀ n, σ (PowerSeries.coeff n f) =
      inverseBolCoeff w d 0 (deplete d q a) n)
    (h : Denom.ClearsFull (integralNeg w d a) (integralPos w d a) X D) :
    Cleared (X+d) D f := by
  intro n hn
  let φ : K →ₐ[ℤ] ℂ := σ.toIntAlgHom
  apply (isIntegral_algHom_iff φ φ.injective).mp
  change IsIntegral ℤ (σ _)
  rw [map_mul,map_natCast,hf]
  exact inverse_clear (clear_depleted h q) hn

theorem cleared_rows {Y r C : ℕ} {f g : PowerSeries K}
    (hf : Cleared Y D f) (hg : Cleared Y C g) {j : ℕ} (hj : j ≤ r) :
    Cleared Y (C * D ^ r) (g * f ^ j) := by
  exact (hg.mul (hf.pow j)).dvd (Nat.mul_dvd_mul_left _ (pow_dvd_pow _ hj))

end Minors
end MockCoefficients
