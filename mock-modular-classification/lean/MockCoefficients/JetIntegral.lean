module

public import MockCoefficients.MaassShadow
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Jet
open Complex Projection Filter Function MeasureTheory Metric
open scoped ComplexConjugate Topology ContDiff Classical


variable {F φ : ℂ → ℂ} {u : ℂ}

def Test (φ : ℂ → ℂ) : Prop :=
  ContDiff ℝ 1 φ ∧ tsupport φ ⊆ closedBall 0 1

theorem Test.compact (h : Test φ) : HasCompactSupport φ :=
  (isCompact_closedBall 0 1).of_isClosed_subset (isClosed_tsupport _) h.2

theorem times_integrable (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hF : ∀ u ∈ tsupport φ, ContinuousAt F u) : Integrable (fun u => F u * φ u) := by
  have hh : Continuous (fun u => F u * φ u) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    by_cases hx : x ∈ tsupport φ
    · exact (hF x hx).mul hφ.continuousAt
    · apply (continuousAt_const (y := (0:ℂ))).congr
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.eventually_mem hx] with u hu
      have h0 : φ u = 0 := notMem_support.mp (fun hs => hu (subset_tsupport _ hs))
      simp [h0]
  exact hh.integrable_of_hasCompactSupport hc.mul_left

theorem Test.right (h : Test φ)
    (hf : ∀ u ∈ closedBall (0:ℂ) 1, ContDiffAt ℝ 1 F u) (v : ℂ) :
    Integrable (fun x => F x * fderiv ℝ φ x v) :=
  times_integrable ((h.1.continuous_fderiv (by simp)).clm_apply continuous_const)
    (h.compact.fderiv_apply ℝ v) fun u hu =>
      (hf u (h.2 (tsupport_fderiv_apply_subset ℝ v hu))).continuousAt

theorem Test.left (h : Test φ)
    (hf : ∀ u ∈ closedBall (0:ℂ) 1, ContDiffAt ℝ 1 F u) (v : ℂ) :
    Integrable (fun x => fderiv ℝ F x v * φ x) :=
  times_integrable h.1.continuous h.compact fun u hu =>
    ((hf u (h.2 hu)).continuousAt_fderiv (by simp)).clm_apply continuousAt_const

theorem Test.parts (h : Test φ)
    (hf : ∀ u ∈ closedBall (0:ℂ) 1, ContDiffAt ℝ 1 F u) (e : ℂ) :
    (∫ x, F x * diff e φ x) = - ∫ x, diff e F x * φ x := by
  have hi (v : ℂ) := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (h.left hf v) (h.right hf v)
    (times_integrable h.1.continuous h.compact fun x hx => (hf x (h.2 hx)).continuousAt)
    (fun x hx => (hf x (h.2 hx)).differentiableAt (by simp))
    (fun x _ => h.1.differentiable (by simp) x)
  have he (x : ℂ) : F x * diff e φ x =
      (2:ℂ)⁻¹ * (F x * fderiv ℝ φ x 1 + e * (F x * fderiv ℝ φ x I)) := by rw [diff]; ring
  have hg (x : ℂ) : diff e F x * φ x =
      (2:ℂ)⁻¹ * (fderiv ℝ F x 1 * φ x + e * (fderiv ℝ F x I * φ x)) := by rw [diff]; ring
  simp_rw [he,hg]
  rw [integral_const_mul,integral_const_mul,
    integral_add (h.right hf 1) ((h.right hf I).const_mul _),
    integral_add (h.left hf 1) ((h.left hf I).const_mul _),
    integral_const_mul,integral_const_mul,hi,hi]
  ring

end Jet
end MockCoefficients
