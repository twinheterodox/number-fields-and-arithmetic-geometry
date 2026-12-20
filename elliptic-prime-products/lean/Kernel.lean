module

public import Oscillation
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section
noncomputable section
namespace PrimeBands
open MeasureTheory Real Set
open scoped ComplexConjugate

/-- The two-sided exponential majorant of a translated unit interval
avoids a smooth cutoff and the need to partition ordinates into blocks. -/
def kernel (d x : ℝ) : ℂ := ↑(exp (-|x|)) * phase d x

theorem weight_pos (d : ℝ) : 0 < weight d := by unfold weight; positivity

theorem kernel_transform (d : ℝ) :
    Integrable (kernel d) ∧ (∫ x, kernel d x) = ↑(2 * weight d) := by
  let l : ℂ := 1 + d * Complex.I
  let r : ℂ := -1 + d * Complex.I
  have hl : 0 < l.re := by simp [l]
  have hr : r.re < 0 := by simp [r]
  have el : Set.EqOn (kernel d) (fun x : ℝ => Complex.exp (l * x)) (Iic 0) := by
    intro x hx
    simp only [kernel, phase,abs_of_nonpos (mem_Iic.mp hx),neg_neg,Complex.ofReal_exp,
      ← Complex.exp_add,Complex.ofReal_mul,l]
    ring_nf
  have er : Set.EqOn (kernel d) (fun x : ℝ => Complex.exp (r * x)) (Ioi 0) := by
    intro x hx
    simp only [kernel,phase,abs_of_pos (mem_Ioi.mp hx),Complex.ofReal_exp,
      ← Complex.exp_add,Complex.ofReal_mul,Complex.ofReal_neg,r]
    ring_nf
  have il : IntegrableOn (kernel d) (Iic 0) :=
    (integrableOn_exp_mul_complex_Iic hl 0).congr_fun el.symm measurableSet_Iic
  have ir : IntegrableOn (kernel d) (Ioi 0) :=
    (integrableOn_exp_mul_complex_Ioi hr 0).congr_fun er.symm measurableSet_Ioi
  have hu := il.union ir
  rw [Iic_union_Ioi,integrableOn_univ] at hu
  refine ⟨hu,?_⟩
  rw [← integral_add_compl measurableSet_Iic hu,compl_Iic,
    setIntegral_congr_fun measurableSet_Iic el,setIntegral_congr_fun measurableSet_Ioi er,
    integral_exp_mul_complex_Iic hl,integral_exp_mul_complex_Ioi hr]
  simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero,weight]
  have hn : l ≠ 0 := fun h => by simp [h] at hl
  have hn' : r ≠ 0 := fun h => by simp [h] at hr
  have hp : (1:ℂ)+(d:ℂ)^2 ≠ 0 := by exact_mod_cast (by positivity : (1:ℝ)+d^2 ≠ 0)
  push_cast
  field_simp
  unfold l r
  linear_combination -2*(d:ℂ)^2 * Complex.I_sq

def packet (γ : ℕ → ℝ) (c : ℕ → ℂ) (s : Finset ℕ) (x : ℝ) :=
  ∑ i ∈ s, c i * phase (γ i) x

private theorem weighted_expansion (γ : ℕ → ℝ) (c : ℕ → ℂ) (s : Finset ℕ) (x : ℝ) :
    exp (-|x|) * ‖packet γ c s x‖^2 =
    ∑ i ∈ s, ∑ j ∈ s, (c i * conj (c j) * kernel (γ i - γ j) x).re := by
  have he (u v : ℝ) : phase (u-v) x = phase u x * conj (phase v x) := by
    rw [← phase_negative,sub_eq_add_neg]
    unfold phase
    rw [add_mul,Complex.ofReal_add,add_mul,Complex.exp_add]
  have hv : (packet γ c s x * conj (packet γ c s x)).re = ‖packet γ c s x‖^2 := by
    rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  rw [← hv,← Complex.re_ofReal_mul]
  unfold packet
  simp only [map_sum,map_mul,Finset.sum_mul,Finset.mul_sum,Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [kernel,he]
  ring_nf

private theorem cross_bound (a b : ℂ) (d : ℝ) :
    Integrable (fun x => (a * conj b * kernel d x).re) ∧
    (∫ x, (a * conj b * kernel d x).re) ≤ (‖a‖^2 + ‖b‖^2)*weight d := by
  have h := (kernel_transform d).1.const_mul (a * conj b)
  refine ⟨h.re, ?_⟩
  change (∫ x, RCLike.re (a * conj b * kernel d x)) ≤ _
  rw [integral_re h,integral_const_mul,(kernel_transform d).2]
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul,norm_mul,RCLike.norm_conj,Complex.norm_real,norm_eq_abs,
    abs_of_pos (mul_pos (by norm_num) (weight_pos d))]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (‖a‖-‖b‖)]) (weight_pos d).le

theorem weighted_bound (γ : ℕ → ℝ) (c : ℕ → ℂ) (s : Finset ℕ) :
    Integrable (fun x => exp (-|x|) * ‖packet γ c s x‖^2) ∧
    (∫ x, exp (-|x|) * ‖packet γ c s x‖^2) ≤
      2 * ∑ i ∈ s, ‖c i‖^2 * ∑ j ∈ s, weight (γ i - γ j) := by
  let f := fun i j x => (c i * conj (c j) * kernel (γ i - γ j) x).re
  have h (i j : ℕ) (_ : j ∈ s) : Integrable (f i j) := (cross_bound ..).1
  have hi (i : ℕ) (_ : i ∈ s) := integrable_finsetSum s (h i)
  simp_rw [weighted_expansion]
  refine ⟨integrable_finsetSum s hi, ?_⟩
  change (∫ x, ∑ i ∈ s, ∑ j ∈ s, f i j x) ≤ _
  rw [integral_finsetSum _ hi]
  refine le_trans (b := ∑ i ∈ s, ∑ j ∈ s, (‖c i‖^2 + ‖c j‖^2)*weight (γ i-γ j)) ?_ ?_
  · apply Finset.sum_le_sum
    intro i _
    rw [integral_finsetSum _ (h i)]
    exact Finset.sum_le_sum fun j _ => (cross_bound ..).2
  · simp only [add_mul,Finset.sum_add_distrib,two_mul,Finset.mul_sum]
    refine add_le_add le_rfl ?_
    rw [Finset.sum_comm]
    exact le_of_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [weight,weight,sub_sq_comm])

/-- Finite exponential sum bound on all subintervals of length at most
one. Coincident ordinates are kept as separate indices. -/
theorem packet_bound (γ : ℕ → ℝ) (c : ℕ → ℂ) (s : Finset ℕ) :
    UnitBound (fun x => (packet γ c s x).im)
      (exp 1 * (2 * ∑ i ∈ s, ‖c i‖^2 * ∑ j ∈ s, weight (γ i-γ j))) := by
  intro a b hab
  let d := fun i => c i * phase (γ i) a
  let f := fun x => exp (-|x|) * ‖packet γ d s x‖^2
  have hi : Integrable f := (weighted_bound γ d s).1
  have hm := (hi.comp_sub_right a).const_mul (exp 1)
  have eq (x : ℝ) : packet γ d s (x-a) = packet γ c s x := by
    unfold packet d
    exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc,← phase_add,add_sub_cancel]
  have hg : IntegrableOn (fun x => (packet γ c s x).im^2) (Ioc a b) :=
    (show Continuous (fun x => (packet γ c s x).im^2) by unfold packet phase; fun_prop).integrableOn_Ioc
  refine ⟨hg,le_trans (integral_mono_ae hg hm.integrableOn ?_) ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    change (packet γ c s x).im^2 ≤ exp 1 * f (x-a)
    unfold f
    rw [eq,← mul_assoc,← exp_add]
    have he : 1 ≤ exp (1+ -|x-a|) := by
      rw [one_le_exp_iff,abs_of_pos (sub_pos.mpr hx.1)]
      linarith [hx.2]
    refine le_trans ?_ (le_mul_of_one_le_left (sq_nonneg _) he)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm _) 2
  · refine (setIntegral_le_integral hm (Filter.Eventually.of_forall
      fun x => by change 0 ≤ exp 1 * f (x-a); unfold f; positivity)).trans ?_
    rw [integral_const_mul,integral_sub_right_eq_self]
    have hu := (weighted_bound γ d s).2
    simp only [d,norm_mul,phase_norm,mul_one] at hu
    exact mul_le_mul_of_nonneg_left hu (exp_pos _).le

end PrimeBands
