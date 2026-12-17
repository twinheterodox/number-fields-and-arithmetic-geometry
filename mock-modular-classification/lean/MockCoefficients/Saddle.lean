module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
noncomputable section
namespace MockCoefficients
open Finset Function


namespace Arcs
open Complex Filter MeasureTheory
open scoped Topology
variable {s b u : ℝ}

/-- Put y = s² and t = s³u. The denominator is 1 − i s u. -/
def denom (x : ℝ) : ℂ := 1 - I * (x : ℂ)

@[simp] theorem denom_re (x : ℝ) : (denom x).re = 1 := by simp [denom]
@[simp] theorem denom_im (x : ℝ) : (denom x).im = -x := by simp [denom]

theorem denom_ne (x : ℝ) : denom x ≠ 0 := by
  intro h
  simpa using congrArg Complex.re h

theorem shifted_ne (x : ℝ) : (x : ℂ) + I ≠ 0 := by
  intro h
  simpa using congrArg Complex.im h

def kernel (k : ℕ) (b s u : ℝ) : ℂ :=
  (((s*u:ℝ) : ℂ) + I)⁻¹ ^ k *
    Complex.exp ((↑(-b * u^2) : ℂ) / denom (s*u))

theorem exp_bound (hb : 0 < b) (h : |s*u| ≤ 1) :
    ‖Complex.exp ((↑(-b * u^2) : ℂ) / denom (s*u))‖ ≤
      Real.exp (-(b/2) * u^2) := by
  rw [norm_exp,Real.exp_le_exp,div_re,ofReal_re,ofReal_im,denom_re,
    mul_one,zero_mul,zero_div,add_zero,normSq_apply,denom_re,denom_im,neg_mul_neg]
  have ht : (s*u)^2 ≤ 1 := by nlinarith [sq_abs (s*u),abs_nonneg (s*u)]
  rw [div_le_iff₀ (by nlinarith [sq_nonneg (s*u)] : (0:ℝ) < 1 * 1 + s*u*(s*u))]
  nlinarith [mul_nonneg (mul_nonneg hb.le (sq_nonneg u)) (sub_nonneg.mpr ht)]

theorem kernel_bound (k : ℕ) (hb : 0 < b) (h : |s*u| ≤ 1) :
    ‖kernel k b s u‖ ≤ Real.exp (-(b/2) * u^2) := by
  have ht : 1 ≤ ‖((s*u:ℝ) : ℂ) + I‖ := by
    simpa using abs_im_le_norm (((s*u:ℝ) : ℂ) + I)
  rw [kernel,norm_mul,norm_pow,norm_inv]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ht))).trans (exp_bound hb h)

theorem continuous_kernel (k : ℕ) (b : ℝ) :
    Continuous (fun p : ℝ × ℝ => kernel k b p.1 p.2) := by
  unfold kernel
  refine (Continuous.pow (Continuous.inv₀ (by fun_prop) (fun _ => shifted_ne _)) _).mul
    (Continuous.cexp (Continuous.div (by fun_prop) ?_ (fun _ => denom_ne _)))
  unfold denom
  fun_prop

@[simp] theorem kernel_zero (k : ℕ) (b u : ℝ) :
    kernel k b 0 u = I⁻¹ ^ k * (Real.exp (-b * u^2) : ℂ) := by
  simp only [kernel,denom,zero_mul,ofReal_zero,zero_add,mul_zero,sub_zero,div_one,ofReal_exp]

end Arcs


namespace Arcs
open Complex Filter MeasureTheory
open scoped Topology
variable {b : ℝ} {s : ℕ → ℝ} {E : ℕ → ℝ → ℂ} {C : ℂ}

def zone (v : ℝ) := {u : ℝ | |v*u| ≤ 1}

theorem measurable_zone (v : ℝ) : MeasurableSet (zone v) :=
  measurableSet_le (by fun_prop) measurable_const

def major (k : ℕ) (b v : ℝ) (e : ℝ → ℂ) :=
  ∫ u in zone v, e u * kernel k b v u

def leading (k : ℕ) (b : ℝ) (C : ℂ) : ℂ :=
  C * I⁻¹ ^ k * Real.sqrt (Real.pi / b)

theorem leading_ne (k : ℕ) (hb : 0 < b) (hc : C ≠ 0) : leading k b C ≠ 0 :=
  mul_ne_zero (mul_ne_zero hc (pow_ne_zero _ (inv_ne_zero I_ne_zero)))
    (ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (div_pos Real.pi_pos hb)).ne')

theorem major_limit (k : ℕ) (hb : 0 < b) (hs : Tendsto s atTop (𝓝 0))
    (he : ∀ᶠ n in atTop, Continuous (E n))
    (ht : ∀ u, Tendsto (fun n => E n u) atTop (𝓝 C))
    {M : ℝ} (hm : ∀ᶠ n in atTop, ∀ u ∈ zone (s n), ‖E n u‖ ≤ M) :
    Tendsto (fun n => major k b (s n) (E n)) atTop (𝓝 (leading k b C)) := by
  let F (n : ℕ) := (zone (s n)).indicator (fun u => E n u * kernel k b (s n) u)
  have hmeas : ∀ᶠ n in atTop, AEStronglyMeasurable (F n) volume := by
    filter_upwards [he] with n hn
    have hcont : Continuous (kernel k b (s n)) :=
      (continuous_kernel k b).comp (continuous_const.prodMk continuous_id)
    exact (hn.mul hcont).aestronglyMeasurable.indicator (measurable_zone _)
  have hbound : ∀ᶠ n in atTop, ∀ᵐ u : ℝ, ‖F n u‖ ≤ |M| * Real.exp (-(b/2)*u^2) := by
    filter_upwards [hm] with n hn
    refine ae_of_all _ fun u => ?_
    by_cases hu : u ∈ zone (s n)
    · unfold F
      rw [Set.indicator_of_mem hu,norm_mul]
      exact mul_le_mul ((hn _ hu).trans (le_abs_self M)) (kernel_bound k hb hu)
        (norm_nonneg _) (abs_nonneg M)
    unfold F
    rw [Set.indicator_of_notMem hu,norm_zero]
    positivity
  have hlim : ∀ᵐ u : ℝ, Tendsto (fun n => F n u) atTop (𝓝 (C * kernel k b 0 u)) := by
    refine ae_of_all _ fun u => ?_
    have hk : Tendsto (fun n => kernel k b (s n) u) atTop (𝓝 (kernel k b 0 u)) :=
      ((continuous_kernel k b).tendsto (0,u)).comp (hs.prodMk_nhds tendsto_const_nhds)
    refine ((ht u).mul hk).congr' ?_
    filter_upwards [((hs.mul_const u).abs).eventually (gt_mem_nhds (by simp : |0*u| < 1))]
      with n hn
    exact (Set.indicator_of_mem (show u ∈ zone (s n) from hn.le)
      (fun v => E n v * kernel k b (s n) v)).symm
  have hd := tendsto_integral_filter_of_dominated_convergence _ hmeas hbound
    ((integrable_exp_neg_mul_sq (half_pos hb)).const_mul |M|) hlim
  simp only [F,integral_indicator (measurable_zone _),kernel_zero,← mul_assoc,
    integral_const_mul,integral_complex_ofReal,integral_gaussian] at hd
  exact hd

end Arcs

end MockCoefficients
