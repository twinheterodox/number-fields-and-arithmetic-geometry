module

public import MockCoefficients.Reduction

@[expose] public section
noncomputable section
namespace MockCoefficients
open Function


namespace Arcs
open Complex Filter MeasureTheory Set
open UpperHalfPlane hiding I
open scoped Matrix Modular MatrixGroups ModularForm Topology Classical

namespace CuspData
variable {H : ℂ → ℂ} {k : ℕ} (D : CuspData k H)

theorem den_center (g : Chart) (z : ℍ) :
    UpperHalfPlane.denom g.val z = (g.val 1 0:ℂ) * ((z:ℂ) - (D.data.center g : ℂ)) := by
  have h₀ : (g.val 1 0:ℂ) ≠ 0 := Int.cast_ne_zero.mpr g.property
  rw [ModularGroup.denom_apply]
  change _ = _ * (_ - (↑(-(g.val 1 1 : ℝ) / (g.val 1 0:ℝ)) : ℂ))
  push_cast
  field_simp
  ring

theorem moebius (g : Chart) (z : ℍ) :
    ((g.val • z : ℍ):ℂ) = (g.val 0 0:ℂ) / (g.val 1 0:ℂ) -
      1 / ((g.val 1 0:ℂ)^2 * ((z:ℂ) - (D.data.center g : ℂ))) := by
  have h₀ : (g.val 1 0:ℂ) ≠ 0 := Int.cast_ne_zero.mpr g.property
  have ht := g.val.det_coe
  rw [Matrix.det_fin_two] at ht
  have he : (g.val 0 0:ℂ) * (g.val 1 1:ℂ) - (g.val 0 1:ℂ) * (g.val 1 0:ℂ) = 1 := by
    exact_mod_cast ht
  rw [sq, mul_assoc,← D.den_center]
  have hn := denom_ne_zero g.val z
  rw [ModularGroup.denom_apply] at hn
  rw [ModularGroup.denom_apply,coe_specialLinearGroup_apply]
  simp only [algebraMap_int_eq,Int.coe_castRingHom,ofReal_intCast]
  rw [div_eq_iff hn,sub_mul,div_mul_eq_div_div,div_mul_cancel₀ _ hn]
  field_simp [h₀]
  linear_combination -he

def adjust (g : Chart) := ((g.val 1 0:ℂ)^k *
  Complex.exp (I * D.μ g.val * ((g.val 0 0:ℂ) / g.val 1 0)))⁻¹

theorem adjust_ne (g : Chart) : D.adjust g ≠ 0 :=
  inv_ne_zero (mul_ne_zero (pow_ne_zero _ (Int.cast_ne_zero.mpr g.property)) (exp_ne_zero _))

theorem normalized (g : Chart) (z : ℍ) :
    D.adjust g * trim k H g.val (D.μ g.val) (g.val • z) =
      H z * ((z:ℂ) - (D.data.center g:ℂ)) ^ k *
        Complex.exp (-I * (D.data.rate g:ℂ) / ((z:ℂ) - (D.data.center g:ℂ))) := by
  have he : (D.data.rate g:ℂ) = (D.μ g.val:ℂ) / (g.val 1 0:ℂ)^2 := by
    change (↑(D.μ g.val / (g.val 1 0:ℝ)^2):ℂ) = _
    push_cast
    rfl
  have h₀ : (g.val 1 0:ℂ) ≠ 0 := Int.cast_ne_zero.mpr g.property
  rw [he,adjust,trim,atCusp_apply,D.den_center,D.moebius,
    mul_sub (I * (D.μ g.val:ℂ)),Complex.exp_sub,mul_pow]
  have hp : ∀ w : ℂ, Complex.exp (-I * ((D.μ g.val:ℂ) / (g.val 1 0:ℂ)^2) / w) =
      (Complex.exp (I * D.μ g.val * (1 / ((g.val 1 0:ℂ)^2 * w))))⁻¹ := by
    intro w
    rw [← Complex.exp_neg]
    congr 1
    simp only [div_eq_mul_inv,mul_inv]
    ring
  rw [hp]
  field_simp [Complex.exp_ne_zero]

end CuspData
end Arcs

end MockCoefficients
