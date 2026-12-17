module

public import MockCoefficients.ThetaLevel
public import MockCoefficients.MinorMass

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Monodromy
open Polynomial Finset Function
open scoped Classical

open Arcs Jet CongruenceSubgroup
open OAI.NumberTheory.Transcendence.MumfordTate.CForms
open scoped Matrix MatrixGroups Modular ModularForm

variable {M r : ℕ} {Γ : Subgroup Change} {A : Change → TensorIndex r → ℂ}

open Minors UpperHalfPlane PowerSeries
variable {K : Type} [Field K]

def thetaCoeff (n : ℕ) : ℕ :=
  if n = 0 then 1 else if ∃ j : ℕ, j^2 = n then 2 else 0

def thetaSeries (K : Type) [Field K] : PowerSeries K := PowerSeries.mk fun n => thetaCoeff n

def param (z : ℍ) := Periodic.qParam 2 z

theorem theta_coeff_sq (n : ℕ) :
    thetaCoeff (n^2) = if n = 0 then 1 else 2 := by
  by_cases hn : n = 0 <;> simp [thetaCoeff,hn]

theorem square_param (z : ℍ) (n : ℕ) :
    param z ^ (n^2) = Complex.exp (Real.pi * Complex.I * (n:ℂ)^2 * z) := by
  rw [param,Periodic.qParam,← Complex.exp_nat_mul,Nat.cast_pow,Complex.ofReal_ofNat]
  congr 1
  ring

theorem theta_expands (σ : K →+* ℂ) :
    Expands σ param (thetaSeries K) (fun z => jacobiTheta z) := by
  intro z
  have hi : Injective (fun n : ℕ => n^2) := fun _ _ h =>
    (sq_eq_sq₀ (Nat.zero_le _) (Nat.zero_le _)).mp h
  simp only [thetaSeries,PowerSeries.coeff_mk,map_natCast]
  apply (hi.hasSum_iff ?_).mp
  · simp only [Function.comp_def,theta_coeff_sq,square_param]
    rw [← hasSum_nat_add_iff' 1,Finset.sum_range_one]
    have h := (hasSum_nat_jacobiTheta z.im_pos).mul_left 2
    rw [mul_div_cancel₀ _ (show (2:ℂ) ≠ 0 by norm_num)] at h
    simpa using h
  · intro n hn
    have hn0 : n ≠ 0 := by rintro rfl; exact hn ⟨0,by simp⟩
    have he : ¬ ∃ j : ℕ, j^2 = n := hn
    simp [thetaCoeff,hn0,he]

theorem theta_mass (σ : K →+* ℂ) (ρ : ℂ) (hr : ‖ρ‖ < 1) :
    Mass σ ρ (thetaSeries K) (2*(1-‖ρ‖)⁻¹) := by
  have h := (hasSum_geometric_of_lt_one (norm_nonneg ρ) hr).mul_left 2
  have hb (n : ℕ) : size σ ρ (thetaSeries K) n ≤ 2*‖ρ‖^n := by
    simp only [size,thetaSeries,PowerSeries.coeff_mk,map_natCast,norm_mul,
      Complex.norm_natCast,norm_pow]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold thetaCoeff
    split_ifs <;> norm_num
  have hs := h.summable.of_nonneg_of_le (size_nonneg _ _ _) hb
  exact ⟨hs,(hs.tsum_le_tsum hb h.summable).trans_eq h.tsum_eq⟩

end Monodromy
end MockCoefficients
