module

public import MockCoefficients.ThetaProducts
public import MockCoefficients.MinorSubtract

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

def signedSeries (K : Type) [Field K] : PowerSeries K :=
  PowerSeries.mk fun n => (-1:K)^n * thetaCoeff n

def numerator (K : Type) [Field K] : PowerSeries K :=
  (16:K)⁻¹ • ((thetaSeries K)^4 - (signedSeries K)^4)

def thetaRatio (z : ℍ) :=
  ((thetaSquare z)^2 - (nextSquare z)^2) / 16

theorem signed_expands (σ : K →+* ℂ) :
    Expands σ param (signedSeries K) (fun z => jacobiTheta (z+1)) := by
  intro z
  let u : ℍ := ⟨z+1,by simpa using z.im_pos⟩
  have he : param u = -param z := param_next z
  refine (theta_expands σ u).congr_fun ?_
  intro n
  rw [he,neg_pow]
  simp only [signedSeries,thetaSeries,PowerSeries.coeff_mk,map_mul,map_neg,map_one,map_pow,
    map_natCast]
  ring

theorem numerator_expands (σ : K →+* ℂ) :
    Expands σ param (numerator K) thetaRatio := by
  have h := (((theta_expands σ).pow 4).sub ((signed_expands σ).pow 4)).scale (16:K)⁻¹
  have he (z : ℍ) : σ (16:K)⁻¹ * (jacobiTheta z ^ 4 - jacobiTheta (z+1) ^ 4) = thetaRatio z := by
    rw [map_inv₀,map_ofNat,thetaRatio,nextSquare,thetaSquare,thetaSquare]
    ring
  exact fun z => he z ▸ h z

theorem signed_mass (σ : K →+* ℂ) (ρ : ℂ) (hr : ‖ρ‖ < 1) :
    Mass σ ρ (signedSeries K) (2*(1-‖ρ‖)⁻¹) := by
  have he : size σ ρ (signedSeries K) = size σ ρ (thetaSeries K) := by
    funext n
    simp [size,signedSeries,thetaSeries,norm_pow]
  rw [Mass,he]
  exact theta_mass _ _ hr

theorem numerator_mass (σ : K →+* ℂ) (ρ : ℂ) (hr : ‖ρ‖ < 1) :
    Mass σ ρ (numerator K) ((2*(1-‖ρ‖)⁻¹)^4) := by
  have h := (((theta_mass σ ρ hr).pow 4).sub ((signed_mass σ ρ hr).pow 4)).scale (16:K)⁻¹
  refine h.mono ?_
  rw [map_inv₀,map_ofNat,norm_inv]
  norm_num
  nlinarith [show 0 ≤ (2*(1-‖ρ‖)⁻¹)^4 by positivity]

end Monodromy
end MockCoefficients
