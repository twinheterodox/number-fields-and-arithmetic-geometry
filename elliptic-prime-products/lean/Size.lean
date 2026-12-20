module

public import Counts

@[expose] public section
noncomputable section
namespace PrimeBands.Counts
open Real MeasureTheory Set Filter

variable {γ : ℕ → ℝ} (Z : Counts γ)

def low := ∑ i ∈ Z.J 0, 1/γ i

theorem low_nonneg : 0 ≤ Z.low :=
  Finset.sum_nonneg fun i _ => (one_div_pos.mpr (Z.pos i)).le

def H := 2*(Z.low + Z.L + Z.B)

theorem Hnonneg : 0 ≤ Z.H :=
  mul_nonneg (by norm_num) (add_nonneg (add_nonneg Z.low_nonneg Z.Lpos.le) Z.bpos)

private theorem high {R : ℝ} (hr : 1 ≤ R) :
    ∑ i ∈ Z.J R \ Z.J 0, 1/γ i ≤ Z.L*R + (R^2/(2*π) + Z.B*R) := by
  let s := Z.J R \ Z.J 0
  let f := fun x => exp (-x)
  have hr' : 0 ≤ R := by linarith
  have hf : IntegrableOn f (Ioc 0 R) := (show Continuous f by unfold f; fun_prop).integrableOn_Ioc
  have hi (i : ℕ) (_ : i ∈ s) :
      IntegrableOn ((Ioi (log (γ i))).indicator f) (Ioc 0 R) := hf.indicator measurableSet_Ioi
  have eq (i) (hi' : i ∈ s) :
      1 / γ i = exp (-R) + ∫ x in Ioc 0 R, (Ioi (log (γ i))).indicator f x := by
    obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hi'
    have hl := (Z.mem_log i R).mp h1
    have hu : 0 ≤ log (γ i) := (lt_of_not_ge fun h => h2 ((Z.mem_log i 0).mpr h)).le
    have he : Ioc 0 R ∩ Ioi (log (γ i)) = Ioc (log (γ i)) R := by
      ext x
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hu.trans_lt h.1,h.2⟩,h.1⟩⟩
    rw [setIntegral_indicator measurableSet_Ioi,he,← intervalIntegral.integral_of_le hl]
    unfold f
    rw [intervalIntegral.integral_comp_neg exp,integral_exp,exp_neg (log _),exp_log (Z.pos i)]
    ring
  have h0 : ((s.card:ℝ)*exp (-R)) ≤ Z.L*R := by
    have hl : (s.card:ℝ) ≤ (Z.J R).card := Nat.cast_le.mpr
      (Finset.card_le_card (Finset.sdiff_subset))
    exact (mul_le_mul_of_nonneg_right (hl.trans (Z.coarse hr)) (exp_pos _).le).trans
      (le_of_eq (by rw [exp_neg]; field_simp))
  rw [Finset.sum_congr rfl eq,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
    ← integral_finsetSum s hi]
  refine add_le_add h0 ?_
  have hg : IntegrableOn (fun x => x/π + Z.B) (Ioc 0 R) :=
    (show Continuous (fun x => x/π + Z.B) by fun_prop).integrableOn_Ioc
  refine (setIntegral_mono_on (integrable_finsetSum s hi) hg measurableSet_Ioc ?_).trans ?_
  · intro x hx
    refine (Z.count_weighted s f x hx.1.le (exp_pos _).le).trans ?_
    unfold f
    rw [mul_assoc,← exp_add,add_neg_cancel,exp_zero,mul_one]
  · have hi' : IntegrableOn (fun x => x/π) (Ioc 0 R) :=
      (show Continuous (fun x : ℝ => x/π) by fun_prop).integrableOn_Ioc
    rw [integral_add hi' (integrableOn_const measure_Ioc_lt_top.ne),integral_div,
      ← intervalIntegral.integral_of_le hr',integral_id,setIntegral_const,volume_real_Ioc,
      smul_eq_mul,sub_zero,max_eq_left hr']
    exact le_of_eq (by ring)

theorem size {R : ℝ} (hr : 1 ≤ R) :
    ∑ i ∈ Z.J R, 2 / γ i ≤ R^2 / π + Z.H*R := by
  have hs := Z.mono (by linarith : (0:ℝ) ≤ R)
  have he : ∀ i, 2 / γ i = 2 * (1 / γ i) := fun i => by ring
  simp_rw [he]
  rw [← Finset.mul_sum,← Finset.sum_sdiff hs]
  change 2*((∑ i ∈ Z.J R \ Z.J 0, 1 / γ i)+Z.low) ≤ _
  have hh := Z.high hr
  unfold H
  rw [show R^2 / (2*π) = (R^2/π)/2 by ring] at hh
  nlinarith [Z.low_nonneg]

def cost := 2*Z.L+Z.low

theorem cost_nonneg : 0 ≤ Z.cost := add_nonneg (mul_nonneg (by norm_num) Z.Lpos.le) Z.low_nonneg

/-- The entropy of the variable-width cells, with small ordinates counted
separately. Uniform cells would waste an extra logarithm. -/
theorem record_bound {R : ℝ} (hr : 1 ≤ R) :
    (∏ i ∈ Z.J R, (⌈exp R / γ i⌉₊:ℝ)) ≤ exp (Z.cost * exp R * R) := by
  have hr' : 0 ≤ R := by linarith
  have hp (i) (_ : i ∈ Z.J R) : 0 < (⌈exp R / γ i⌉₊:ℝ) := by
    have := Z.pos i
    positivity
  rw [← log_le_iff_le_exp (Finset.prod_pos hp),log_prod fun i hi => (hp i hi).ne']
  let f := fun _ : ℝ => (1:ℝ)
  let g := fun i => (Ioi (log (γ i))).indicator f
  have hi (i) (_ : i ∈ Z.J R) : IntegrableOn (g i) (Ioc 0 R) :=
    (IntegrableOn.indicator (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioi)
  have hc (i) (hi' : i ∈ Z.J R) :
      log ⌈exp R / γ i⌉₊ ≤ 1 + (if i ∈ Z.J 0 then 1/γ i else 0) +
        ∫ x in Ioc 0 R, g i x := by
    have h := (Z.mem_log i R).mp hi'
    have hv := (Z.mem i R).mp hi'
    have hu := Z.pos i
    have hl : (⌈exp R / γ i⌉₊:ℝ) ≤ 2*(exp R / γ i) := by
      linarith [Nat.ceil_lt_add_one (div_pos (exp_pos R) hu).le,(one_le_div hu).mpr hv]
    refine (log_le_log (hp i hi') hl).trans ?_
    have he : Ioc 0 R ∩ Ioi (log (γ i)) = Ioc (max 0 (log (γ i))) R := by
      ext x
      exact ⟨fun h => ⟨max_lt h.1.1 h.2,h.1.2⟩,
        fun h => ⟨⟨(max_lt_iff.mp h.1).1,h.2⟩,(max_lt_iff.mp h.1).2⟩⟩
    unfold g f
    rw [log_mul (by norm_num) (by positivity),log_div (exp_pos R).ne' hu.ne',log_exp,
      setIntegral_indicator measurableSet_Ioi,he,setIntegral_const,volume_real_Ioc,smul_eq_mul,
      max_eq_left (sub_nonneg.mpr (max_le hr' h)),mul_one]
    have h2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    split
    next hh =>
      rw [max_eq_left ((Z.mem_log i 0).mp hh)]
      have hl' := log_le_sub_one_of_pos (inv_pos.mpr hu)
      rw [log_inv] at hl'
      rw [one_div]
      linarith
    next hh =>
      rw [max_eq_right (lt_of_not_ge (mt (Z.mem_log i 0).mpr hh)).le]
      linarith
  have hc' := Finset.sum_le_sum hc
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,
    ← Finset.sum_filter,← integral_finsetSum _ hi] at hc'
  have he : (Z.J R).filter (fun i => i ∈ Z.J 0) = Z.J 0 := by
    ext i
    exact Finset.mem_filter.trans (and_iff_right_of_imp fun h => Z.mono hr' h)
  rw [he] at hc'
  have hj : IntegrableOn (fun x => (R/π+Z.B)*exp x) (Ioc 0 R) :=
    (show Continuous (fun x => (R/π+Z.B)*exp x) by fun_prop).integrableOn_Ioc
  have hk : (∫ x in Ioc 0 R, ∑ i ∈ Z.J R, g i x) ≤ Z.L*exp R*R := by
    refine (setIntegral_mono_on (integrable_finsetSum _ hi) hj measurableSet_Ioc ?_).trans ?_
    · intro x hx
      refine (Z.count_weighted _ f x hx.1.le zero_le_one).trans ?_
      unfold f
      rw [mul_one]
      gcongr
      exact hx.2
    · rw [integral_const_mul,← intervalIntegral.integral_of_le hr',integral_exp,exp_zero]
      have hb := Z.bpos
      have hl : R/π+Z.B ≤ Z.L*R := by unfold L; simp only [div_eq_mul_inv]; nlinarith
      rw [mul_right_comm Z.L]
      exact mul_le_mul hl (by linarith) (sub_nonneg.mpr (one_le_exp_iff.mpr hr'))
        (mul_nonneg Z.Lpos.le hr')
  refine hc'.trans ((add_le_add (add_le_add (Z.coarse hr) (le_refl Z.low)) hk).trans ?_)
  have h := le_mul_of_one_le_right Z.low_nonneg
    (one_le_mul_of_one_le_of_one_le (one_le_exp_iff.mpr hr') hr)
  unfold cost
  linarith

end PrimeBands.Counts
