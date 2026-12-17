module

public import MockCoefficients.WronskianSlow
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Wronskian
open Finset Function
open scoped Classical

open Arcs Jet Monodromy Minors UpperHalfPlane
open scoped Matrix MatrixGroups Modular ModularForm

theorem geometric_size {y : ℝ} (hy : 0 < y) :
    (1-Real.exp (-2*Real.pi*y/2))⁻¹ ≤ 1 + y⁻¹ := by
  rw [show -2*Real.pi*y/2 = -(Real.pi*y) by ring,Real.exp_neg]
  have h : 1+y ≤ Real.exp (Real.pi*y) :=
    (by nlinarith [Real.pi_gt_three] : 1+y ≤ Real.pi*y+1).trans (Real.add_one_le_exp _)
  have hp : 0 < 1 - (Real.exp (Real.pi*y))⁻¹ :=
    sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
  rw [inv_le_iff_one_le_mul₀ hp]
  field_simp
  rw [mul_comm Real.pi y] at h
  linarith

theorem theta_size (z : ℍ) : ‖jacobiTheta z‖ ≤ 2 * (1 + z.im⁻¹) := by
  let σ := RingHom.id ℂ
  have he := theta_expands σ z
  have hs := theta_mass σ (param z)
    (Periodic.norm_qParam_lt_one (by norm_num : 0 < (2:ℝ)) z.im_pos)
  dsimp only at he
  rw [← he.tsum_eq]
  apply (norm_tsum_le_tsum_norm he.summable.norm).trans
  apply hs.2.trans
  rw [param,Periodic.norm_qParam]
  exact mul_le_mul_of_nonneg_left (geometric_size z.im_pos) (by norm_num)

theorem theta_moved (g : Change) (z : ℍ) (hz : 1 ≤ z.im) :
    ‖jacobiTheta (g • z : ℍ)‖ ≤ 2 * (1 + ‖den g z‖^2) := by
  apply (theta_size _).trans
  rw [ModularGroup.im_smul_eq_div_normSq,Complex.normSq_eq_norm_sq,den_eq,inv_div]
  gcongr
  exact div_le_self (sq_nonneg _) hz

theorem slow_theta (g : Change) : Slow (fun z => jacobiTheta (g • z : ℍ)) := by
  apply (((slow_const 1).add ((slow_den g).norm.pow 2)).scale 2).dom
  intro z hz
  apply (theta_moved g z hz).trans_eq
  rw [show (2:ℂ)*(1+(‖den g z‖:ℂ)^2) = ((2*(1+‖den g z‖^2):ℝ):ℂ) by push_cast; rfl,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ 2*(1+‖den g z‖^2))]

theorem slow_square (g : Change) : Slow (fun z => thetaSquare (g • z : ℍ)) :=
  (slow_theta g).pow 2

theorem slow_next (g : Change) : Slow (fun z => nextSquare (g • z : ℍ)) := by
  have he (z : ℍ) : (↑(ModularGroup.T • z) : ℂ) = z + 1 := by
    rw [← zpow_one ModularGroup.T,modular_T_zpow_smul,coe_vadd]
    simp [add_comm]
  simpa only [mul_smul,he,nextSquare] using slow_square (ModularGroup.T*g)

end Wronskian
end MockCoefficients
