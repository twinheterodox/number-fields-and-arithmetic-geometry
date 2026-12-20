module
public import Abel
@[expose] public section
noncomputable section
namespace PrimeBands
open Real MeasureTheory Set Filter

theorem ipos {a b t : ℝ} (ha : 0 < a) (ht : t ∈ Icc a b) : 0 < t :=
  ha.trans_le ht.1

theorem inv_der {x : ℝ} (h : 0 < x) :
    HasDerivAt (fun t : ℝ => t⁻¹) (-(1 / x^2)) x := by
  simpa [one_div] using hasDerivAt_inv h.ne'

theorem kernel_int {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => 1/t^2) volume a b ∧
    (∫ t in a..b, 1/t^2) = a⁻¹ - b⁻¹ := by
  have hg : ContinuousOn (fun t => 1/t^2) (Icc a b) :=
    continuousOn_const.div (continuousOn_id.pow 2) (fun t ht => (sq_pos_of_pos (ipos ha ht)).ne')
  have hi : IntervalIntegrable (fun t => 1/t^2) volume a b := hg.intervalIntegrable_of_Icc hab
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
    (f := fun t : ℝ => t⁻¹) (f' := fun t => -(1/t^2))
    (by rw [uIcc_of_le hab]; exact fun _ ht => inv_der (ipos ha ht)) hi.neg
  rw [intervalIntegral.integral_neg] at h
  exact ⟨hi, by linarith⟩

theorem kernel_bound {a b C : ℝ} (ha : 0 < a) (hab : a ≤ b) (hc : 0 ≤ C)
    {f : ℝ → ℝ} (hi : IntervalIntegrable f volume a b)
    (h : ∀ t ∈ Icc a b, |f t| ≤ C * (1/t^2)) : |∫ t in a..b, f t| ≤ C/a := by
  refine (intervalIntegral.abs_integral_le_integral_abs hab).trans
    ((intervalIntegral.integral_mono_on hab hi.abs ((kernel_int ha hab).1.const_mul C) h).trans ?_)
  rw [intervalIntegral.integral_const_mul,(kernel_int ha hab).2,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (inv_nonneg.mpr (ha.le.trans hab))) hc

theorem weighted_int {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {f : ℝ → ℝ} (hi : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun t => f t * (1/t^2)) volume a b := by
  apply hi.mul_continuousOn
  rw [uIcc_of_le hab]
  exact continuousOn_const.div (continuousOn_id.pow 2) fun t ht => (sq_pos_of_pos (ipos ha ht)).ne'

theorem primitive_bound {a b C : ℝ} (ha : 0 < a) (hab : a ≤ b) (hc : 0 ≤ C)
    {f : ℝ → ℝ} (hi : IntervalIntegrable f volume a b)
    (h : ∀ t ∈ Icc a b, |∫ x in a..t, f x| ≤ C) :
    |∫ t in a..b, f t * (1/t^2)| ≤ 3*C/a^2 := by
  let G := fun t => ∫ x in a..t, f x
  let F := fun t : ℝ => 1/t^2
  have hg : AbsolutelyContinuousOnInterval G a b :=
    hi.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have hf : AbsolutelyContinuousOnInterval F a b := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    rw [uIcc_of_le hab]
    exact contDiffOn_const.div (contDiffOn_id.pow 2) fun t ht => (sq_pos_of_pos (ipos ha ht)).ne'
  have he : (∫ t in a..b, f t * (1/t^2)) = ∫ t in a..b, F t * deriv G t := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hi.ae_hasDerivAt_integral] with t ht hu
    have hh : HasDerivAt G (f t) t := ht (uIoc_subset_uIcc hu) a (by simp)
    rw [hh.deriv,mul_comm]
  have hz : G a = 0 := by simp [G]
  rw [he,hf.integral_mul_deriv_eq_deriv_mul hg,hz,mul_zero,sub_zero]
  refine (abs_sub _ _).trans ?_
  have hb : |F b * G b| ≤ C/a^2 := by
    rw [abs_mul,abs_of_nonneg (by unfold F; positivity : 0 ≤ F b),div_eq_inv_mul]
    exact mul_le_mul (by simp only [F,one_div]; gcongr) (h b ⟨hab,le_rfl⟩)
      (abs_nonneg _) (by positivity)
  have hj : |∫ t in a..b, deriv F t * G t| ≤ (2*C/a)/a := by
    refine kernel_bound ha hab (by positivity)
      (hf.intervalIntegrable_deriv.mul_continuousOn hg.continuousOn) ?_
    intro t ht
    have hp := ipos ha ht
    have hd : HasDerivAt F (-(2 / t^3)) t := by
      convert (((hasDerivAt_id' t).pow 2).inv (show t^2 ≠ 0 from by positivity)) using 1
      · ext x; simp [F]
      · norm_num; field_simp
    rw [hd.deriv,abs_mul,abs_neg,abs_of_pos (by positivity : 0 < 2/t^3)]
    calc
      _ ≤ 2/t^3 * C := mul_le_mul_of_nonneg_left (h t ht) (by positivity)
      _ = 2*C/t * (1/t^2) := by ring
      _ ≤ _ := by gcongr; exact ht.1
  rw [div_div,← sq] at hj
  rw [show 3*C/a^2 = C/a^2 + 2*C/a^2 by ring]
  exact add_le_add hb hj

end PrimeBands
