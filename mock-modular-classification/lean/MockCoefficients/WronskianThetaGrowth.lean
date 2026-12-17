module

public import MockCoefficients.WronskianThetaSize
public import MockCoefficients.WronskianMoved

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Wronskian
open Finset Function
open scoped Classical

open Arcs Jet Monodromy Minors UpperHalfPlane
open scoped Matrix MatrixGroups Modular ModularForm

theorem slow_num (g : Change) : Slow (fun z => numFun (g • z : ℍ)) := by
  simpa only [numFun,div_eq_mul_inv,mul_comm] using
    (((slow_square g).pow 2).sub ((slow_next g).pow 2)).scale (16:ℂ)⁻¹

theorem slow_denFun (g : Change) : Slow (fun z => denFun (g • z : ℍ)) :=
  (slow_square g).pow 2

theorem slow_w (g : Change) : Slow (fun z => wValue (g • z)) :=
  (((moved_deriv num_diff (slow_num g)).scale slopeUnit).mul (slow_denFun g)).sub
    ((slow_num g).mul ((moved_deriv den_diff (slow_denFun g)).scale slopeUnit))

theorem slow_j (g : Change) : Slow (fun z => jValue (g • z)) :=
  ((moved_deriv theta_square_holo (slow_square g)).scale slopeUnit).mul ((slow_denFun g).pow 2)

theorem slow_basic (g : Change) (a b s : ℕ) : Slow (fun z => basicValue a b s (g • z)) :=
  (((slow_square g).pow a).mul ((slow_j g).pow b)).mul ((slow_w g).pow _)

theorem slow_twist (g : Change) (n L : ℕ) : Slow (fun z => twistPart n L (g • z)) :=
  ((slow_num g).pow n).mul ((slow_denFun g).pow _)

theorem slow_factor (g : Change) (k : ℕ) : Slow (fun z => actionFactor g k z) := by
  simpa only [actionFactor,inv_pow] using (slow_inv g).pow k

theorem moved_weight (g : Change) (k : ℕ) (F : ℍ → ℂ) (z : ℍ) :
    (F ∣[(k:ℤ)] g) z = F (g • z) * actionFactor g k z := by
  rw [ModularForm.SL_slash_apply,zpow_neg,zpow_natCast,actionFactor,den_eq]

end Wronskian
end MockCoefficients
