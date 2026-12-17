module

public import MockCoefficients.PeriodFrame
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable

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

open ModularGroup Complex
open UpperHalfPlane hiding I

def thetaSquare (z : ℂ) := jacobiTheta z ^ 2

def fixes (F : ℍ → ℂ) : Subgroup Change where
  carrier := {g | F ∣[(1:ℤ)] g = F}
  one_mem' := SlashAction.slash_one _ _
  mul_mem' := by
    intro a b ha hb
    change F ∣[(1:ℤ)] (a*b) = F
    rw [SlashAction.slash_mul,show F ∣[(1:ℤ)] a = F from ha]
    exact hb
  inv_mem' := by
    intro a ha
    have he := congrArg (fun G : ℍ → ℂ => G ∣[(1:ℤ)] a⁻¹)
      (show F ∣[(1:ℤ)] a = F from ha)
    rw [← SlashAction.slash_mul,mul_inv_cancel,SlashAction.slash_one] at he
    exact he.symm

theorem theta_square_holo (z : ℂ) (hz : z ∈ upper) :
    DifferentiableAt ℂ thetaSquare z := (differentiableAt_jacobiTheta hz).pow 2

theorem theta_inversion : restrictH thetaSquare ∣[(1:ℤ)] S =
    (-Complex.I) • restrictH thetaSquare := by
  funext z
  rw [ModularForm.SL_slash_apply,zpow_neg,zpow_one,ModularGroup.denom_apply]
  simp only [restrictH,thetaSquare,jacobiTheta_S_smul,mul_pow,← Complex.cpow_mul_ofNat,
    div_mul_cancel₀ _ (show (2:ℂ) ≠ 0 by norm_num),Complex.cpow_one,
    Pi.smul_apply,smul_eq_mul]
  have hd : (S 1 0:ℂ) * (z:ℂ) + S 1 1 = z := by simp [S]
  rw [hd]
  have hz : (z:ℂ) ≠ 0 := ne_of_apply_ne Complex.im (by simpa using z.im_pos.ne')
  field_simp

theorem theta_two : T^2 ∈ fixes (restrictH thetaSquare) := by
  change restrictH thetaSquare ∣[(1:ℤ)] (T^2) = restrictH thetaSquare
  funext z
  rw [ModularForm.SL_slash_apply,zpow_neg,zpow_one]
  simp only [restrictH,thetaSquare,jacobiTheta_T_sq_smul]
  have he : UpperHalfPlane.denom (T^2 : Change) z = 1 := by
    rw [show T^(2:ℕ) = T^(2:ℤ) from rfl,ModularGroup.denom_apply,coe_T_zpow]
    simp
  rw [he,inv_one,mul_one]

def shearU (k : ℤ) : Change := T^(2*k)

def shearL (k : ℤ) : Change := ⟨!![1,0;2*k,1],down_det _⟩

theorem shearU_mem (k : ℤ) : shearU k ∈ fixes (restrictH thetaSquare) := by
  rw [shearU,zpow_mul]
  exact (fixes _).zpow_mem theta_two k

theorem shear_switch (k : ℤ) : S * shearL k = shearU (-k) * S := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_mul]
  fin_cases i <;> fin_cases j <;>
    simp [S,shearU,shearL,coe_T_zpow,Matrix.mul_apply,Fin.sum_univ_two]

theorem shearL_mem (k : ℤ) : shearL k ∈ fixes (restrictH thetaSquare) := by
  have he : restrictH thetaSquare ∣[(1:ℤ)] (S*shearL k) =
      restrictH thetaSquare ∣[(1:ℤ)] S := by
    rw [shear_switch,SlashAction.slash_mul,
      show restrictH thetaSquare ∣[(1:ℤ)] shearU (-k) = _ from shearU_mem (-k)]
  rw [SlashAction.slash_mul,theta_inversion,ModularForm.SL_smul_slash] at he
  change restrictH thetaSquare ∣[(1:ℤ)] (shearL k) = restrictH thetaSquare
  funext z
  exact mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero) (congrFun he z)

end Monodromy
end MockCoefficients
