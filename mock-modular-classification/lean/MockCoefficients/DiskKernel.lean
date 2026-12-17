module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import MockCoefficients.JetIntegral
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Jet
open Complex Projection Filter Function MeasureTheory Metric
open scoped ComplexConjugate Topology ContDiff Classical


def gap (u : ℂ) := 1 - ‖u‖^2
def bump (u : ℂ) : ℂ := expNegInvGlue (gap u)
def density (u : ℂ) : ℝ := (gap u)⁻¹ ^ 2 * expNegInvGlue (gap u)
def kernelWeight (u : ℂ) : ℂ := density u

theorem gap_smooth : ContDiff ℝ 1 gap :=
  contDiff_const.sub (contDiff_norm_sq ℝ)

theorem gap_nonpos {u : ℂ} (hu : u ∉ closedBall (0:ℂ) 1) : gap u ≤ 0 := by
  simp only [mem_closedBall,dist_zero_right,not_le] at hu
  exact sub_nonpos.mpr (one_le_pow₀ hu.le)

theorem bump_test : Test bump := by
  refine ⟨ofRealCLM.contDiff.comp (expNegInvGlue.contDiff.comp gap_smooth),
    closure_minimal (fun u hu => ?_) isClosed_closedBall⟩
  by_contra h
  exact hu (by simp [bump,expNegInvGlue.zero_of_nonpos (gap_nonpos h)])

theorem density_smooth : ContDiff ℝ 1 density := by
  have hh : ContDiff ℝ 1 (fun t : ℝ => t⁻¹ ^ 2 * expNegInvGlue t) := by
    convert! expNegInvGlue.contDiff_polynomial_eval_inv_mul (n := 1) (Polynomial.X ^ 2) using 1
    funext t
    rw [Polynomial.eval_pow,Polynomial.eval_X]
  exact hh.comp gap_smooth

theorem density_support : tsupport density ⊆ closedBall (0:ℂ) 1 := by
  refine closure_minimal (fun u hu => ?_) isClosed_closedBall
  by_contra h
  exact hu (by simp [density,expNegInvGlue.zero_of_nonpos (gap_nonpos h)])

theorem kernelWeight_test : Test kernelWeight := by
  refine ⟨ofRealCLM.contDiff.comp density_smooth,?_⟩
  exact (tsupport_comp_subset (g := ofRealCLM) (by simp) density).trans density_support

theorem mass_ne : (∫ u, kernelWeight u) ≠ 0 := by
  have hc : HasCompactSupport density :=
    (isCompact_closedBall 0 1).of_isClosed_subset (isClosed_tsupport _) density_support
  have hh : 0 < ∫ u, density u := density_smooth.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    hc (fun u => mul_nonneg (sq_nonneg _) (expNegInvGlue.nonneg _))
    (x := 0) (by simp [density,gap])
  exact (integral_complex_ofReal (f := density)).trans_ne (ofReal_ne_zero.mpr hh.ne')

theorem bump_gradient (u : ℂ) (v : ℂ) :
    fderiv ℝ bump u v = -2 * kernelWeight u * (v * conj u).re := by
  have hg : HasDerivAt expNegInvGlue (density u) (gap u) := by
    simpa [density] using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 (gap u)
  have hx := (hasStrictFDerivAt_norm_sq u).hasFDerivAt.const_sub (1:ℝ)
  have hj := ofRealCLM.hasFDerivAt.comp u (hg.hasFDerivAt.comp u hx)
  unfold bump
  erw [hj.fderiv]
  simp [kernelWeight,Complex.inner]
  ring

theorem bump_dz (u : ℂ) : dz bump u = -conj u * kernelWeight u := by
  rw [dz,diff,bump_gradient,bump_gradient]
  simp only [one_mul,conj_re,I_mul_re,conj_im,neg_neg]
  rw [show conj u = (u.re:ℂ) - I * u.im by apply Complex.ext <;> simp]
  ring

end Jet
end MockCoefficients
