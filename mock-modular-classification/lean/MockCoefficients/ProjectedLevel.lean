module

public import MockCoefficients.TranslatedLevel

@[expose] public section
noncomputable section
namespace MockCoefficients
open Function


namespace Coordinates
open Complex Arcs
open UpperHalfPlane hiding I
open scoped Matrix MatrixGroups Modular ModularForm Classical

open Projection
open scoped ComplexConjugate

theorem invariant_project {M q : ℕ} (hq : 0 < q) (w r : ℕ)
    {H : ℂ → ℂ} {k : ℤ}
    (h : ∀ g ∈ CongruenceSubgroup.Gamma M, restrictH H ∣[k] g = restrictH H) :
    ∀ s ∈ CongruenceSubgroup.Gamma (M*q^2),
      restrictH (project w q r H) ∣[k] s = restrictH (project w q r H) := by
  intro s hs
  have he : restrictH (project w q r H) = ∑ j ∈ Finset.range q,
      ((q:ℂ)⁻¹ * (phase q r j)⁻¹) • (restrictH H ∘ move one_pos (((w:ℤ)*j:ℤ)/ (q:ℚ))) := by
    funext z
    simp [restrictH,project,average,Finset.mul_sum,Finset.sum_apply,
      move,affine,shift,mul_assoc]
  rw [he,SlashAction.sum_slash]
  apply Finset.sum_congr rfl
  intro j _
  rw [ModularForm.SL_smul_slash,invariant_translation hq _ h s hs]

theorem anti_dilation {F : ℂ → ℂ} {m : ℝ} {z : ℂ}
    (h : DifferentiableAt ℝ F (m * z)) :
    anti (fun u => F (m*u)) z = m * anti F (m*z) := by
  have hd := h.hasFDerivAt.comp (f := fun u => (m:ℂ)*u) z
    ((hasFDerivAt_id (𝕜 := ℝ) z).const_mul (m:ℂ))
  unfold anti
  erw [hd.fderiv]
  have he (v : ℂ) : fderiv ℝ F (m*z) (m*v) = m * fderiv ℝ F (m*z) v := by
    simpa only [real_smul] using (fderiv ℝ F (m*z)).map_smul m v
  simp only [ContinuousLinearMap.comp_apply,_root_.smul_apply,
    ContinuousLinearMap.id_apply,smul_eq_mul,he]
  ring

theorem xi_dilation (s : ℕ) {F : ℂ → ℂ} {m : ℝ} (hm : 0 < m) {z : ℂ}
    (h : DifferentiableAt ℝ F (m * z)) :
    xi s (fun u => F (m*u)) z = (m:ℂ) ^ (s+1) * xi s F (m*z) := by
  rw [xi,xi,anti_dilation h,map_mul,conj_ofReal]
  have hn : (m:ℂ) ≠ 0 := ofReal_ne_zero.mpr hm.ne'
  simp only [mul_im,ofReal_re,ofReal_im,zero_mul,add_zero,ofReal_mul,mul_pow,
    mul_inv,pow_succ]
  field_simp

end Coordinates

end MockCoefficients
