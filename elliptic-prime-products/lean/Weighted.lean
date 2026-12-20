module
public import Integrals
@[expose] public section
noncomputable section
namespace PrimeBands
open Real MeasureTheory Set Filter

namespace LocalData

def coeff (E : LocalData) (n : ℕ) := log (E.factor n) * log n

theorem log_product (E : LocalData) (y : ℝ) :
    logSum (fun n => E.coeff n * (log n)⁻¹) y = log (E.product (exp y)) := by
  rw [product,log_prod (fun p _ => (E.factor_pos p).ne')]
  refine (Finset.sum_congr (s₂ := Finset.Icc 2 ⌊exp y⌋₊) (g := fun n => log (E.factor n))
    rfl fun n hn => ?_).trans ?_
  · have hn' : (1:ℝ) < n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    change E.coeff n * (log n)⁻¹ = log (E.factor n)
    rw [coeff, mul_inv_cancel_right₀ (log_pos hn').ne']
  · apply Finset.sum_subset
    · intro n hn
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hn).2)
    · intro n hn hn'
      have hp : ¬ n.Prime := fun h => hn' (Finset.mem_Icc.mpr
        ⟨h.two_le,Nat.le_of_lt_succ (Finset.mem_range.mp hn)⟩)
      simp [factor,hp]

theorem log_change (E : LocalData) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    log (E.product (exp b)) - log (E.product (exp a)) =
    logSum E.coeff b / b - logSum E.coeff a / a +
      ∫ t in a..b, logSum E.coeff t * (1/t^2) := by
  have h := partial_summation E.coeff hab (f := fun x => x⁻¹) (g := fun t => 1/t^2)
    (fun _ ht => inv_der (ipos ha ht))
    (continuousOn_const.div (continuousOn_id.pow 2) (fun _ ht => (sq_pos_of_pos (ipos ha ht)).ne'))
  rw [E.log_product,E.log_product,← div_eq_mul_inv,← div_eq_mul_inv] at h
  exact h

theorem log_ratio (E : LocalData) {C y : ℝ} (hc : 0 < C) (r : ℕ) (hy : 0 < y) :
    log (ratio E.product C r (exp y)) = log (E.product (exp y)) - (log C + r * log y) := by
  rw [ratio,log_exp,log_div (E.product_pos _).ne' (by positivity), log_mul hc.ne' (by positivity),
    log_pow]

end LocalData

def Variation (w : ℝ → ℝ) (K : ℝ) : Prop :=
  ∀ a b, 2 ≤ a → a ≤ b → |w b - w a| ≤ K / a

def remainder (E : LocalData) (C : ℝ) (r : ℕ) (U : ℝ → ℝ) (y : ℝ) :=
  log (ratio E.product C r (exp y)) - U y / y

theorem linear_integral {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (r z : ℝ) :
    (∫ t in a..b, (r*t + z)*(1/t^2)) = r*(log b - log a) + z*(a⁻¹ - b⁻¹) := by
  have hb := ha.trans_le hab
  have h : IntervalIntegrable (fun t : ℝ => t⁻¹) volume a b :=
    (continuousOn_id.inv₀ fun _ ht => (ipos ha ht).ne').intervalIntegrable_of_Icc hab
  calc
    _ = ∫ t in a..b, r*t⁻¹ + z*(1/t^2) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hab]
      intro t ht
      have := ipos ha ht
      field_simp
    _ = _ := by
      rw [intervalIntegral.integral_add (h.const_mul _) ((kernel_int ha hab).1.const_mul _),
        intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,(kernel_int ha hab).2,
        integral_inv_of_pos ha hb,log_div hb.ne' ha.ne']

theorem weighted_change (E : LocalData) {C : ℝ} (hc : 0 < C) (r : ℕ) {U w : ℝ → ℝ}
    {K D : ℝ} (hk : 0 ≤ K) (hd : 0 ≤ D) (hw : Variation w K) (hu : LocallyIntegrable U volume)
    (hp : ∀ a b : ℝ, |∫ t in a..b, U t| ≤ D)
    (he : ∀ᵐ t : ℝ, 2 ≤ t → logSum E.coeff t = r*t + w t + U t) :
    ∀ᵐ a : ℝ, 2 ≤ a → ∀ᵐ b : ℝ, a ≤ b →
      |remainder E C r U b - remainder E C r U a| ≤ (2*K+3*D)/a^2 := by
  filter_upwards [he] with a ha ha'
  filter_upwards [he] with b hb hab
  have hap : 0 < a := by linarith
  have hbp := hap.trans_le hab
  have hi : IntervalIntegrable U volume a b :=
    intervalIntegrable_iff.mpr ((hu.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
  have hv := weighted_int hap hab hi
  have hl : IntervalIntegrable (fun t => (r*t + w a)*(1/t^2)) volume a b :=
    weighted_int hap hab (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hs := weighted_int hap hab (partial_int E.coeff hab)
  let e := fun t => logSum E.coeff t * (1/t^2) - (r*t + w a)*(1/t^2) - U t * (1/t^2)
  have he' : IntervalIntegrable e volume a b := (hs.sub hl).sub hv
  have he'' : |∫ t in a..b, e t| ≤ K / a^2 := by
    rw [sq,← div_div]
    have heq : (∫ t in a..b, e t) = ∫ t in a..b, (w t - w a)*(1/t^2) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [he] with t ht ht'
      rw [uIoc_of_le hab] at ht'
      unfold e
      rw [ht (ha'.trans ht'.1.le)]
      ring
    rw [heq]
    apply kernel_bound hap hab (by positivity)
    · apply he'.congr_ae
      filter_upwards [ae_restrict_of_ae he,ae_restrict_mem measurableSet_uIoc] with t ht ht'
      rw [uIoc_of_le hab] at ht'
      unfold e
      rw [ht (ha'.trans ht'.1.le)]
      ring
    · intro t ht
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1/t^2)]
      exact mul_le_mul_of_nonneg_right (hw a t ha' ht.1) (by positivity)
  have hu' := primitive_bound hap hab hd hi (fun t _ => hp a t)
  have hw' : |(w b - w a)/b| ≤ K/a^2 := by
    rw [abs_div,abs_of_pos hbp,sq,← div_div]
    gcongr; exact hw a b ha' hab
  have hid : remainder E C r U b - remainder E C r U a =
      (w b - w a)/b + (∫ t in a..b, e t) + ∫ t in a..b, U t*(1/t^2) := by
    unfold e remainder
    rw [intervalIntegral.integral_sub (hs.sub hl) hv,intervalIntegral.integral_sub hs hl,
      linear_integral hap hab, E.log_ratio hc r hbp,E.log_ratio hc r hap]
    have h := E.log_change hap hab
    rw [ha ha',hb (ha'.trans hab)] at h
    rw [sub_eq_iff_eq_add.mp h]
    field_simp
    ring
  rw [hid, show (2*K+3*D)/a^2 = (K/a^2+K/a^2)+3*D/a^2 by ring]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hw' he'')) hu')

end PrimeBands
