module

public import MockCoefficients.DiskMean

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Jet
open Complex Projection Filter Function MeasureTheory Metric
open scoped ComplexConjugate Topology ContDiff Classical


variable {φ F : ℂ → ℂ}

theorem Test.deriv_int (h : Test φ) (e : ℂ) : Integrable (diff e φ) := by
  have hh (v : ℂ) : Integrable (fun u => fderiv ℝ φ u v) :=
    ((h.1.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (h.compact.fderiv_apply ℝ v)
  exact ((hh 1).add ((hh I).const_mul e)).const_mul _

theorem Test.bound (h : Test φ) (e : ℂ) {C : ℝ}
    (hf : ∀ u ∈ closedBall (0:ℂ) 1, ‖F u‖ ≤ C) :
    ‖∫ u, F u * diff e φ u‖ ≤ C * ∫ u, ‖diff e φ u‖ := by
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le ((h.deriv_int e).norm.const_mul _)
  refine ae_of_all _ fun u => ?_
  by_cases hu : u ∈ tsupport φ
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hf u (h.2 hu)) (norm_nonneg _)
  · simp [diff,fderiv_of_notMem_tsupport ℝ hu]

def ordinate (u : ℂ) : ℂ := 2 + u.im
def probe (r : ℕ) (u : ℂ) := kernelWeight u * (ordinate u ^ r)⁻¹

theorem ordinate_ne {u : ℂ} (hu : u ∈ closedBall (0:ℂ) 1) : ordinate u ≠ 0 := by
  simp only [mem_closedBall,dist_zero_right] at hu
  have hh := abs_le.mp ((abs_im_le_norm u).trans hu)
  intro he
  have hr := congrArg Complex.re he
  simp [ordinate] at hr
  linarith

theorem probe_test (r : ℕ) : Test (probe r) := by
  refine ⟨contDiff_iff_contDiffAt.mpr (fun u => ?_),
    (tsupport_mul_subset_left (f := kernelWeight) (g := fun u => (ordinate u ^ r)⁻¹)).trans
      kernelWeight_test.2⟩
  by_cases hu : u ∈ tsupport kernelWeight
  · have hh : ContDiffAt ℝ 1 ordinate u :=
      contDiffAt_const.add (ofRealCLM.contDiff.contDiffAt.comp u imCLM.contDiff.contDiffAt)
    exact kernelWeight_test.1.contDiffAt.mul
      ((hh.pow r).inv (pow_ne_zero _ (ordinate_ne (kernelWeight_test.2 hu))))
  · apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport kernelWeight).isOpen_compl.eventually_mem hu] with v hv
    have hz : kernelWeight v = 0 := notMem_support.mp (fun hs => hv (subset_tsupport _ hs))
    simp [probe,hz]

theorem probe_cancel (r : ℕ) (u : ℂ) : ordinate u ^ r * probe r u = kernelWeight u := by
  by_cases hu : u ∈ tsupport kernelWeight
  · have hn := ordinate_ne (kernelWeight_test.2 hu)
    unfold probe
    field_simp
  · have hz : kernelWeight u = 0 := notMem_support.mp (fun hs => hu (subset_tsupport _ hs))
    simp [probe,hz]

end Jet
end MockCoefficients
