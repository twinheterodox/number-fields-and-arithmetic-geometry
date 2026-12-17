module

public import MockCoefficients.UpperTriangular

@[expose] public section
noncomputable section
namespace MockCoefficients
open Function


namespace Coordinates
open Complex Arcs
open UpperHalfPlane hiding I
open scoped Matrix MatrixGroups Modular ModularForm Classical

def move {a : ℚ} (ha : 0 < a) (b : ℚ) (z : ℍ) : ℍ :=
  ⟨affine a b z,by
    simp [affine]
    exact mul_pos (by exact_mod_cast ha) z.im_pos⟩

theorem numerator (s : Change) (z : ℍ) :
    ((s • z : ℍ) : ℂ) * UpperHalfPlane.denom s z =
      (s 0 0:ℂ)*z + s 0 1 := by
  rw [coe_specialLinearGroup_apply]
  simp only [algebraMap_int_eq,Int.coe_castRingHom,ofReal_intCast]
  have h := denom_ne_zero s z
  rw [ModularGroup.denom_apply] at h ⊢
  exact div_mul_cancel₀ _ h

theorem linear (s : Change) {a : ℚ} (ha : 0 < a) (b : ℚ)
    (p q : ℤ) (z : ℍ) :
    ((p:ℂ) * (move ha b (s • z):ℂ) + q) * UpperHalfPlane.denom s z =
      (((p:ℚ)*(a*s 0 0 + b*s 1 0) + q*s 1 0:ℚ):ℂ)*z +
      (((p:ℚ)*(a*s 0 1 + b*s 1 1) + q*s 1 1:ℚ):ℂ) := by
  have h := numerator s z
  rw [ModularGroup.denom_apply] at h ⊢
  unfold move affine
  push_cast
  linear_combination (p:ℂ) * a * h

theorem coordinates (s : Change) {a : ℚ} (ha : 0 < a) (b : ℚ) :
    ∃ (g : Change) (u v t : ℚ) (hu : 0 < u), t ≠ 0 ∧ ∀ z : ℍ,
      g • move ha b (s • z) = move hu v z ∧
      UpperHalfPlane.denom g (move ha b (s • z)) * UpperHalfPlane.denom s z = (t:ℂ) := by
  have h := s.det_coe
  rw [Matrix.det_fin_two] at h
  have e : (s 0 0:ℚ)*s 1 1 - (s 0 1:ℚ)*s 1 0 = 1 := by exact_mod_cast h
  have hd : 0 < (a*s 0 0+b*s 1 0)*(s 1 1:ℚ)-(a*s 0 1+b*s 1 1)*(s 1 0:ℚ) := by
    refine ha.trans_eq ?_
    linear_combination -a*e
  obtain ⟨g,u,v,t,hu,ht,hA,hB,hC,hD⟩ := decompose hd
  refine ⟨g,u,v,t,hu,ht,fun z => ?_⟩
  have h₁ := linear s ha b (g 1 0) (g 1 1) z
  rw [hC,hD,Rat.cast_zero,zero_mul,zero_add,← ModularGroup.denom_apply] at h₁
  refine ⟨?_,h₁⟩
  have h₀ := linear s ha b (g 0 0) (g 0 1) z
  rw [hA,hB,← numerator, mul_assoc,h₁] at h₀
  apply UpperHalfPlane.ext
  apply mul_right_cancel₀ (show (t:ℂ) ≠ 0 by exact_mod_cast ht)
  rw [h₀]
  simp only [move,affine,coe_mk,Rat.cast_mul]
  ring

end Coordinates


namespace Coordinates
open Complex Arcs
open UpperHalfPlane hiding I
open scoped Matrix MatrixGroups Modular ModularForm Classical

/-- Weight k may be negative. The scalar is independent of z and rational.
All cusp changes for rational translations and dilations are covered. -/
theorem slash_affine (k : ℤ) (s : Change) {a : ℚ} (ha : 0 < a) (b : ℚ) :
    ∃ (g : Change) (u v t : ℚ) (hu : 0 < u), t ≠ 0 ∧
      ∀ (F : ℍ → ℂ) (z : ℍ), ((F ∘ move ha b) ∣[k] s) z =
        (t:ℂ) ^ (-k) * (F ∣[k] g⁻¹) (move hu v z) := by
  obtain ⟨g,u,v,t,hu,ht,h⟩ := coordinates s ha b
  refine ⟨g,u,v,t,hu,ht,fun F z => ?_⟩
  let Z := move ha b (s • z)
  have e : ((F ∣[k] g⁻¹) ∣[k] g) Z = F Z := by
    rw [← SlashAction.slash_mul,inv_mul_cancel,SlashAction.slash_one]
  rw [ModularForm.SL_slash_apply] at e
  rw [ModularForm.SL_slash_apply,comp_apply,← (h z).1,← (h z).2,mul_zpow]
  change F Z * _ = _
  rw [← e]
  ring

end Coordinates

end MockCoefficients
