module

public import MockCoefficients.ThetaParity
public import MockCoefficients.MinorRadius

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

open Minors UpperHalfPlane
variable {K : Type} [Field K]

def twistFactor (K : Type) [Field K] (n H : ℕ) :=
  numerator K ^ n * (thetaSeries K ^ 4) ^ (H-n)

theorem ratio_eq (z : ℍ) (hz : thetaSquare z ≠ 0) :
    thetaRatio z = thetaCoord z * jacobiTheta z ^ 4 := by
  have he : thetaSquare z ^ 2 = jacobiTheta z ^ 4 := by
    rw [thetaSquare,← pow_mul]
  rw [thetaCoord,thetaRatio,← he,div_mul_eq_div_div]
  exact (div_mul_cancel₀ _ (pow_ne_zero 2 hz)).symm

theorem twist_expands (σ : K →+* ℂ) {n H : ℕ} :
    Expands σ param (twistFactor K n H)
      (fun z => thetaRatio z ^ n * (jacobiTheta z ^ 4) ^ (H-n)) :=
  ((numerator_expands σ).pow n).mul (((theta_expands σ).pow 4).pow _)

theorem twist_value {n H : ℕ} (hn : n ≤ H) (z : ℍ) (hz : thetaSquare z ≠ 0) :
    thetaRatio z ^ n * (jacobiTheta z ^ 4) ^ (H-n) =
      (jacobiTheta z ^ 4)^H * thetaCoord z ^ n := by
  rw [ratio_eq z hz,mul_pow,mul_assoc,← pow_add,Nat.add_sub_of_le hn,mul_comm]

theorem twist_integral (K : Type) [Field K] [CharZero K] (X n H : ℕ) :
    Cleared X 1 (twistFactor K n H) := by
  have ht : Cleared X 1 (thetaSeries K) := by
    intro i _
    rw [Nat.cast_one,one_mul,thetaSeries,PowerSeries.coeff_mk]
    exact isIntegral_natCast _
  simpa only [twistFactor,one_pow,one_mul] using
    ((numerator_integral K X).pow n).mul ((ht.pow 4).pow (H-n))

theorem twist_mass (σ : K →+* ℂ) (ρ : ℂ) (hr : ‖ρ‖ < 1) {n H : ℕ} (hn : n ≤ H) :
    Mass σ ρ (twistFactor K n H) (((2*(1-‖ρ‖)⁻¹)^4)^H) := by
  have h := ((numerator_mass σ ρ hr).pow n).mul (((theta_mass σ ρ hr).pow 4).pow (H-n))
  rwa [← pow_add,Nat.add_sub_of_le hn] at h

end Monodromy
end MockCoefficients
