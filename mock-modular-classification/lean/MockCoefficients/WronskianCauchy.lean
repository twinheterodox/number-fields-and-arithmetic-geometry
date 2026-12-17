module

public import MockCoefficients.WronskianBound
public import Mathlib.Analysis.Complex.Liouville

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Wronskian
open Finset Function
open scoped Classical

open Arcs Jet UpperHalfPlane Asymptotics Filter Metric
variable {x : ℝ} {F : ℍ → ℂ} {f : ℂ → ℂ}

def OnStrips (x : ℝ) (F : ℍ → ℂ) :=
  ∀ R : ℝ, ∃ C A : ℝ, ∀ z : ℍ, A ≤ z.im → |z.re| ≤ R →
    ‖F z‖ ≤ C * rate x z

theorem OnStrips.decay (h : OnStrips x F) : Decay vertical x F := by
  obtain ⟨C,A,hA⟩ := h 1
  apply IsBigO.of_bound C
  rw [vertical,eventually_map]
  apply (atImInfty_mem _).mpr
  refine ⟨A,fun z hz => ?_⟩
  have hc := center_re z
  have hh := hA (center z) (by rwa [center_im]) (by rw [abs_of_nonneg hc.1]; exact hc.2.le)
  simpa [rate,Real.norm_of_nonneg (Real.exp_pos _).le] using hh

theorem nearby {z : ℍ} {u : ℂ} (h : dist u (z:ℂ) ≤ 1) :
    |u.im-z.im| ≤ 1 ∧ |u.re-z.re| ≤ 1 := by
  rw [dist_eq_norm] at h
  exact ⟨(Complex.abs_im_le_norm (u-z)).trans h,(Complex.abs_re_le_norm (u-z)).trans h⟩

theorem nearby_rate {z u : ℍ} (h : |u.im-z.im| ≤ 1) (x : ℝ) :
    rate x u ≤ Real.exp |-2 * Real.pi * x| * rate x z := by
  unfold rate
  rw [← Real.exp_add,Real.exp_le_exp]
  have he : (-2 * Real.pi * x)*(u.im-z.im) ≤ |-2 * Real.pi * x| := le_trans (le_abs_self ((-2 * Real.pi * x)*(u.im-z.im)))
    (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) h)
  linarith

theorem OnStrips.deriv (h : OnStrips x (restrictH f)) (ha : AnalyticOnNhd ℂ f upper) :
    OnStrips x (restrictH (deriv f)) := by
  intro R
  obtain ⟨C,A,hA⟩ := h (R+1)
  refine ⟨|C| * Real.exp |-2 * Real.pi * x|,max 2 (A+1),fun z hz hr => ?_⟩
  have hz' := le_trans (le_max_left _ _) hz
  have hm := le_trans (le_max_right _ _) hz
  have hu (u : ℂ) (h : dist u (z:ℂ) ≤ 1) : u ∈ upper := by
    change 0 < u.im
    linarith [(abs_le.mp (nearby h).1).1]
  have hd : DiffContOnCl ℂ f (ball (z:ℂ) 1) :=
    ha.differentiableOn.diffContOnCl_ball (fun u h => hu u (mem_closedBall.mp h))
  rw [restrictH,← div_one (|C| * _ * _)]
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le one_pos hd
  intro u h
  have h' := (mem_sphere.mp h).le
  let v : ℍ := ⟨u,hu u h'⟩
  have hi : |v.im-z.im| ≤ 1 := (nearby h').1
  have he : |v.re-z.re| ≤ 1 := (nearby h').2
  have hr' : |v.re| ≤ R+1 := by
    apply abs_le.mpr
    constructor <;> linarith [(abs_le.mp hr).1,(abs_le.mp hr).2,(abs_le.mp he).1,(abs_le.mp he).2]
  apply le_trans (hA v (by linarith [(abs_le.mp hi).1]) hr')
  rw [mul_assoc]
  exact mul_le_mul (le_abs_self _) (nearby_rate hi _) (Real.exp_pos _).le (abs_nonneg _)

theorem OnStrips.iterated (h : OnStrips x (restrictH f)) (ha : AnalyticOnNhd ℂ f upper)
    (j : ℕ) : Decay vertical x (restrictH (iteratedDeriv j f)) := by
  suffices OnStrips x (restrictH (iteratedDeriv j f)) from this.decay
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv (fun z hz => analytic_derivatives (ha z hz) _)

end Wronskian
end MockCoefficients
