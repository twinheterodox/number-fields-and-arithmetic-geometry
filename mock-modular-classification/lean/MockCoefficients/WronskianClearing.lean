module

public import MockCoefficients.WronskianTheta

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Wronskian
open Finset Function
open scoped Classical

open Arcs Jet Monodromy UpperHalfPlane CongruenceSubgroup
open scoped Matrix MatrixGroups Modular ModularForm
variable {g : Change}

theorem num_diff (z : ℂ) (hz : z ∈ upper) : DifferentiableAt ℂ numFun z :=
  (((theta_square_holo z hz).pow 2).sub ((next_holo z hz).pow 2)).div_const _

theorem den_diff (z : ℂ) (hz : z ∈ upper) : DifferentiableAt ℂ denFun z :=
  (theta_square_holo z hz).pow 2

theorem w_transform (hg : g ∈ Gamma 4) (z : ℍ) :
    wValue (g • z) = den g z ^ 6 * wValue z := by
  rw [wValue,wValue,second_deriv num_diff (num_transform hg),
    second_deriv den_diff (den_transform hg),num_transform hg,den_transform hg]
  ring

def jShift (z : ℍ) := slopeUnit * thetaSquare z * (denFun z)^2

theorem j_transform (hg : g ∈ Gamma 4) (z : ℍ) :
    jValue (g • z) = den g z ^ 6 * ((g 1 0 : ℂ) * jShift z + den g z * jValue z) := by
  rw [jValue,jValue,jShift,square_deriv hg,den_transform hg]
  ring

def twistPart (n L : ℕ) (z : ℍ) := numFun z ^ n * denFun z ^ (L-n)

theorem twist_transform (hg : g ∈ Gamma 4) {n L : ℕ} (hn : n ≤ L) (z : ℍ) :
    twistPart n L (g • z) = den g z ^ (2*L) * twistPart n L z := by
  rw [twistPart,twistPart,num_transform hg,den_transform hg,mul_pow,mul_pow,
    mul_mul_mul_comm,← pow_add,Nat.add_sub_of_le hn,← pow_mul]

def panel (H : ℂ → ℂ) (a b j s n L : ℕ) (z : ℍ) :=
  twistPart n L z * basicValue a b s z * H z ^ j

theorem panel_transform (H : ℂ → ℂ) (hg : g ∈ Gamma 4) {b s n L : ℕ}
    (a j : ℕ) (hb : b ≤ s) (hn : n ≤ L) (z : ℍ) :
    (panel H a b j s n L ∣[((6*s+2*L:ℕ):ℤ)] g) z =
      twistPart n L z * wValue z ^ (s-b) * (den g z * thetaSquare z)^a *
        ((g 1 0:ℂ)*jShift z+den g z*jValue z)^b * H (g • z : ℍ)^j := by
  rw [ModularForm.SL_slash_apply,zpow_neg,zpow_natCast,← div_eq_mul_inv,
    div_eq_iff (pow_ne_zero _ (denom_ne_zero g z)),← den_eq,panel,twist_transform hg hn,
    basicValue,square_transform hg,j_transform hg,w_transform hg,mul_pow (den g z ^ 6),
    mul_pow (den g z ^ 6),pow_add (den g z),pow_mul (den g z) 6]
  have he : (den g z ^ 6)^s = (den g z ^ 6)^b * (den g z ^ 6)^(s-b) := by
    rw [← pow_add,Nat.add_sub_of_le hb]
  rw [he]
  ring

end Wronskian
end MockCoefficients
