module

public import MockCoefficients.ThetaEuler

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

def W (K : Type) [Field K] :=
  euler (numerator K) * thetaSeries K ^ 4 - numerator K * euler (thetaSeries K ^ 4)

def J (K : Type) [Field K] := euler (thetaSeries K ^ 2) * (thetaSeries K ^ 4)^2

def wValue (z : ℍ) :=
  slopeUnit * deriv numFun z * denFun z - numFun z * (slopeUnit * deriv denFun z)

def jValue (z : ℍ) := slopeUnit * deriv thetaSquare z * (denFun z)^2

theorem w_expands {K : Type} [Field K] (σ : K →+* ℂ) :
    Expands σ param (W K) wValue := by
  have hn : Expands σ param (numerator K) (restrictH numFun) := numerator_expands σ
  exact ((euler_expands hn).mul (den_expands σ)).sub (hn.mul (euler_expands (den_expands σ)))

theorem j_expands {K : Type} [Field K] (σ : K →+* ℂ) :
    Expands σ param (J K) jValue :=
  (euler_expands (square_expands σ)).mul ((den_expands σ).pow 2)

theorem coord_div : thetaCoord = fun z => numFun z / denFun z := by
  funext z
  rw [thetaCoord,div_mul_eq_div_div]
  rfl

theorem w_derivative (z : ℍ) (hz : z ∈ regularPoints) :
    wValue z = deriv thetaCoord z * (slopeUnit * denFun z ^ 2) := by
  let σ := RingHom.id ℂ
  have hn : Expands σ param (numerator ℂ) (restrictH numFun) := numerator_expands σ
  have ha := (param_series hn).holo z.im_pos
  have hp := (param_series (den_expands σ)).holo z.im_pos
  have he : denFun z ≠ 0 := pow_ne_zero 2 hz.1
  rw [coord_div]
  change wValue z = deriv (numFun / denFun) z * _
  rw [(ha.hasDerivAt.div hp.hasDerivAt he).deriv,wValue]
  conv_rhs => rw [mul_left_comm,div_mul_cancel₀ _ (pow_ne_zero _ he)]
  ring

theorem w_nonzero (z : ℍ) (hz : z ∈ regularPoints) : wValue z ≠ 0 := by
  rw [w_derivative z hz]
  exact mul_ne_zero hz.2 (mul_ne_zero slope_unit_ne (pow_ne_zero 2 (pow_ne_zero 2 hz.1)))

theorem j_identity (z : ℍ) (hz : z ∈ regularPoints) :
    jValue z = wValue z * (periods thetaSquare thetaCoord z).2 := by
  rw [w_derivative z hz]
  dsimp only [periods,jValue]
  rw [mul_comm (deriv thetaCoord z),mul_assoc _ (deriv thetaCoord z),mul_div_cancel₀ _ hz.2]
  ring

end Monodromy
end MockCoefficients
