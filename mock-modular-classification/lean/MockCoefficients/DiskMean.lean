module

public import MockCoefficients.DiskKernel

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Jet
open Complex Projection Filter Function MeasureTheory Metric
open scoped ComplexConjugate Topology ContDiff Classical


variable {G : ℂ → ℂ}

theorem inner_mem (u : ℂ) (hu : u ∈ closedBall (0:ℂ) 1) : ball (0:ℂ) 2 ∈ 𝓝 u :=
  isOpen_ball.mem_nhds (closedBall_subset_ball (by norm_num : (1:ℝ) < 2) hu)

theorem zero_weighted (hg : DifferentiableOn ℂ G (ball (0:ℂ) 2)) :
    (∫ u, (conj (G u) - conj (G 0)) * kernelWeight u) = 0 := by
  have hd := (differentiableOn_dslope (c := (0:ℂ)) (s := ball 0 2)
    (ball_mem_nhds _ (by norm_num))).mpr hg
  let f := fun u => conj (dslope G 0 u)
  have hf (u : ℂ) (hu : u ∈ closedBall (0:ℂ) 1) : ContDiffAt ℝ 1 f u :=
    conjCLE.contDiff.contDiffAt.comp u
      ((hd.analyticAt (inner_mem u hu)).contDiffAt.restrict_scalars ℝ)
  have hi := bump_test.parts hf (-I)
  have hzero (u : ℂ) : diff (-I) f u * bump u = 0 := by
    by_cases hu : u ∈ tsupport bump
    · exact mul_eq_zero_of_left (dz_conj (hd.differentiableAt
        (inner_mem u (bump_test.2 hu)))) _
    · rw [notMem_support.mp (fun h => hu (subset_tsupport _ h)),mul_zero]
  have he (u : ℂ) : f u * diff (-I) bump u = -((conj (G u) - conj (G 0)) * kernelWeight u) := by
    have hh := congrArg conj (sub_smul_dslope G 0 u)
    simp only [sub_zero,smul_eq_mul,map_mul,map_sub] at hh
    have hb : diff (-I) bump u = -conj u * kernelWeight u := bump_dz u
    rw [← hh,hb]
    unfold f
    ring
  simp_rw [he,hzero] at hi
  rw [integral_neg] at hi
  simpa using hi

theorem disk_average (hg : DifferentiableOn ℂ G (ball (0:ℂ) 2)) :
    (∫ u, conj (G u) * kernelWeight u) = conj (G 0) * ∫ u, kernelWeight u := by
  have ha : Integrable (fun u => conj (G u) * kernelWeight u) :=
    times_integrable kernelWeight_test.1.continuous kernelWeight_test.compact
      (fun u hu => conjCLE.continuous.continuousAt.comp
        (hg.differentiableAt (inner_mem u (kernelWeight_test.2 hu))).continuousAt)
  have hb := kernelWeight_test.1.continuous.integrable_of_hasCompactSupport
    (μ := volume) kernelWeight_test.compact
  have hi := zero_weighted hg
  simp only [sub_mul] at hi
  rw [integral_sub ha (hb.const_mul _),integral_const_mul,sub_eq_zero] at hi
  exact hi

end Jet
end MockCoefficients
