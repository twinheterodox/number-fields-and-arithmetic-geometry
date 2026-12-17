module

public import MockCoefficients.FrameBracket
public import MockCoefficients.FrameCalculus

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace FrameSpan
open Finset Function
open scoped Classical

open Arcs Jet Wronskian Monodromy Minors UpperHalfPlane CongruenceSubgroup PowerSeries
open scoped Matrix MatrixGroups Modular ModularForm
variable {Γ : Subgroup Change} {w a b s n L : ℕ} {K : Type} [Field K]

def origin (hw : w ≠ 0) := PowerSeries.expand w hw (thetaSeries ℂ ^ 2)

theorem origin_ne (hw : w ≠ 0) : origin hw ≠ 0 := by
  have he : constantCoeff (origin hw) = 1 := by
    rw [origin,constantCoeff_expand,map_pow,(theta_constant _).1,one_pow]
  exact fun h => one_ne_zero (he.symm.trans (by rw [h,map_zero]))

theorem origin_exp (hw : w ≠ 0) : Represents w 0 (origin hw) (restrictH thetaSquare) := by
  have he : Expands (RingHom.id ℂ) (commonParam w) (origin hw) (restrictH thetaSquare) := by
    apply Expands.reindex
    simp only [common_theta hw]
    exact square_expands _
  intro z
  simp only [pow_zero,one_mul]
  exact he z

def first (z : ℂ) := slopeUnit * deriv thetaSquare z * denFun z ^ 2

def determinant (z : ℂ) :=
  slopeUnit * deriv numFun z * denFun z - numFun z * (slopeUnit * deriv denFun z)

theorem slope_ne (hw : 0 < w) : slope w ≠ 0 :=
  left_ne_zero_of_mul_eq_one (slope_inv hw)

theorem det_scalar (hw : 0 < w) (hΓ : Γ ≤ Gamma 4) :
    Scalar Γ 6 0 determinant := by
  have he : determinant = fun z => (slopeUnit / slope w) * bracket w denFun numFun z := by
    funext z
    rw [determinant,bracket,delta,delta]
    field_simp [slope_ne hw]
  rw [he]
  exact ((square_scalar hΓ).bracket (ratio_scalar hΓ) w).scale _

theorem first_layer (hw : 0 < w) (hΓ : Γ ≤ Gamma 4) :
    Layers Γ w 7 0 1 first := by
  have he : first = layer w 1 (fun z => (slopeUnit / slope w) * denFun z ^ 2) := by
    funext z
    rw [first,layer,pow_one,line,delta]
    field_simp [slope_ne hw]
  rw [he]
  exact .basis (((square_scalar hΓ).pow 2).scale _) le_rfl (by decide)

def baseProduct (a b s : ℕ) (z : ℂ) :=
  thetaSquare z ^ a * first z ^ b * determinant z ^ (s-b)

theorem power_layers {f : ℂ → ℂ} {k r : ℕ} (h : Layers Γ w k 0 r f) (n : ℕ) :
    Layers Γ w (k*n) 0 (r*n) (fun z => f z ^ n) := by
  induction n with
  | zero => simpa using (scalar_const Γ 1).layers w 0
  | succ n ih =>
    simp only [pow_succ,Nat.mul_succ]
    exact ih.mul h

theorem base_layers (hw : 0 < w) (hΓ : Γ ≤ Gamma 4) (a : ℕ) (hb : b ≤ s) :
    Layers Γ w (6*s+(a+b)) 0 (a+b) (baseProduct a b s) := by
  have h := ((((base_scalar hΓ).pow a).layers w a).mul
    (power_layers (first_layer hw hΓ) b)).mul (((det_scalar hw hΓ).pow (s-b)).layers w 0)
  simp only [one_mul,zero_mul,Nat.add_zero] at h
  rw [show 6*s+(a+b) = a+7*b+6*(s-b) by omega]
  exact h

end FrameSpan
end MockCoefficients
