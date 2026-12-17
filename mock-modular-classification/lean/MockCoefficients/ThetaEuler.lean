module

public import MockCoefficients.CommonParam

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

open UpperHalfPlane Minors
variable {K : Type} [Field K] {σ : K →+* ℂ} {f : PowerSeries K} {F : ℂ → ℂ}

def euler (f : PowerSeries K) := PowerSeries.mk fun n => (n:K) * PowerSeries.coeff n f
def slopeUnit := (Jet.scale / 2)⁻¹

theorem slope_unit_ne : slopeUnit ≠ 0 :=
  inv_ne_zero (div_ne_zero Jet.scale_ne (by norm_num))

theorem param_series (hf : Expands σ param f (restrictH F)) :
    QSeries 2 F (fun n => σ (PowerSeries.coeff n f)) :=
  ⟨by norm_num,fun z hz => hf ⟨z,hz⟩⟩

theorem euler_expands (hf : Expands σ param f (restrictH F)) :
    Expands σ param (euler f) (fun z => slopeUnit * deriv F z) := by
  have h := param_series hf
  intro z
  have he := (h.derivative.sum _ z.im_pos).mul_left slopeUnit
  rw [dz_holo (h.holo z.im_pos)] at he
  refine he.congr_fun ?_
  intro n
  simp only [param,euler,PowerSeries.coeff_mk,map_mul,map_natCast,Jet.frequency,
    Complex.ofReal_ofNat,slopeUnit,mul_assoc]
  rw [inv_mul_cancel_left₀ (div_ne_zero Jet.scale_ne (by norm_num : (2:ℂ) ≠ 0))]

theorem euler_cleared {X : ℕ} (hf : Cleared X 1 f) : Cleared X 1 (euler f) := by
  intro n hn
  have h := hf n hn
  rw [Nat.cast_one,one_mul] at h
  rw [Nat.cast_one,one_mul,euler,PowerSeries.coeff_mk]
  exact (isIntegral_natCast _).mul h

def numFun (z : ℂ) := (thetaSquare z ^ 2 - nextSquare z ^ 2) / 16
def denFun (z : ℂ) := thetaSquare z ^ 2

theorem den_expands (σ : K →+* ℂ) :
    Expands σ param (thetaSeries K ^ 4) (restrictH denFun) := by
  have he (z : ℍ) : jacobiTheta z ^ 4 = denFun z := by
    rw [denFun,thetaSquare,← pow_mul]
  intro z
  rw [restrictH,← he]
  exact (theta_expands σ).pow 4 z

theorem square_expands (σ : K →+* ℂ) :
    Expands σ param (thetaSeries K ^ 2) (restrictH thetaSquare) :=
  (theta_expands σ).pow 2

end Monodromy
end MockCoefficients
