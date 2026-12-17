module

public import MockCoefficients.ProjectedLevel
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section
noncomputable section
namespace MockCoefficients
open Finset Function


namespace Jet
open Complex Projection Filter
open scoped ComplexConjugate Topology ContDiff Classical

/-- The two Wirtinger operators are obtained for e = -I and e = I. -/
def diff (e : ℂ) (F : ℂ → ℂ) (z : ℂ) :=
  (2:ℂ)⁻¹ * (fderiv ℝ F z 1 + e * fderiv ℝ F z I)

abbrev dz := diff (-I)
abbrev db := diff I

variable {F G : ℂ → ℂ} {z : ℂ}

theorem split (F : ℂ → ℂ) (z v : ℂ) :
    fderiv ℝ F z v = dz F z * v + db F z * conj v := by
  have he : v.re • (1:ℂ) + v.im • I = v := by simp [real_smul]
  conv_lhs => rw [← he,map_add,map_smul,map_smul]
  unfold dz db diff
  conv_rhs => rw [← re_add_im v]
  simp only [real_smul,map_add,map_mul,conj_ofReal,conj_I]
  ring_nf
  simp [I_sq]

theorem smooth_diff (h : ContDiffAt ℝ ∞ F z) (e : ℂ) :
    ContDiffAt ℝ ∞ (diff e F) z := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ F) z := h.fderiv_right (by simp)
  exact contDiffAt_const.mul ((hd.clm_apply contDiffAt_const).add
    (contDiffAt_const.mul (hd.clm_apply contDiffAt_const)))

theorem derivative_diff (h : ContDiffAt ℝ ∞ F z) (e v : ℂ) :
    fderiv ℝ (diff e F) z v = (2:ℂ)⁻¹ * (fderiv ℝ (fderiv ℝ F) z v 1 +
      e * fderiv ℝ (fderiv ℝ F) z v I) := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ F) z := h.fderiv_right (by simp)
  have he (u : ℂ) := (hd.differentiableAt (by simp)).hasFDerivAt.clm_apply
    (hasFDerivAt_const u z (𝕜 := ℝ))
  have h₁ := ((he 1).add ((he I).const_mul e)).const_mul (2:ℂ)⁻¹
  unfold diff
  erw [h₁.fderiv]
  simp [mul_add]

theorem commute (h : ContDiffAt ℝ ∞ F z) (e d : ℂ) :
    diff e (diff d F) z = diff d (diff e F) z := by
  have hs := h.isSymmSndFDerivAt (by simp)
  conv_lhs => rw [diff]
  conv_rhs => rw [diff]
  simp only [derivative_diff h,hs I 1]
  ring

theorem diff_congr (h : F =ᶠ[𝓝 z] G) (e : ℂ) :
    diff e F z = diff e G z := by
  rw [diff,diff,h.fderiv_eq]

theorem diff_const_mul (h : DifferentiableAt ℝ F z) (e a : ℂ) :
    diff e (fun u => a * F u) z = a * diff e F z := by
  rw [diff,diff,(h.hasFDerivAt.const_mul a).fderiv]
  simp only [_root_.smul_apply,smul_eq_mul]
  ring

theorem diff_mul (hf : DifferentiableAt ℝ F z) (hg : DifferentiableAt ℝ G z) (e : ℂ) :
    diff e (fun u => F u * G u) z = diff e F z * G z + F z * diff e G z := by
  rw [diff,diff,diff]
  erw [(hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv]
  simp
  ring

end Jet

end MockCoefficients
