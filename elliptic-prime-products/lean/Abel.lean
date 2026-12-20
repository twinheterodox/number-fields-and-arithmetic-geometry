module
public import Explicit
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

@[expose] public section
noncomputable section
namespace PrimeBands
open Real MeasureTheory Set Filter

theorem cutoff (n : ℕ) (hn : 2 ≤ n) (t : ℝ) : n ≤ ⌊exp t⌋₊ ↔ log n ≤ t := by
  have h : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [Nat.le_floor_iff (exp_pos t).le, log_le_iff_le_exp h]

theorem partial_eq {b t : ℝ} (ht : t ≤ b) (c : ℕ → ℝ) :
    logSum c t = ∑ n ∈ Finset.Icc 2 ⌊exp b⌋₊, (Ici (log n)).indicator (fun _ => c n) t := by
  have he : Finset.Icc 2 ⌊exp t⌋₊ =
      (Finset.Icc 2 ⌊exp b⌋₊).filter (fun n : ℕ => log n ≤ t) := by
    ext n
    rw [Finset.mem_filter,Finset.mem_Icc,Finset.mem_Icc]
    exact ⟨fun h => ⟨⟨h.1,h.2.trans (Nat.floor_mono (exp_le_exp.mpr ht))⟩,
      (cutoff _ h.1 _).mp h.2⟩,fun h => ⟨h.1.1,(cutoff _ h.1.1 _).mpr h.2⟩⟩
  simp only [logSum,steps,he,Finset.sum_filter,Set.indicator,mem_Ici]

theorem partial_int (c : ℕ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    IntervalIntegrable (logSum c) volume a b := by
  rw [intervalIntegrable_iff, uIoc_of_le hab]
  refine IntegrableOn.congr_fun (f := fun t => ∑ n ∈ Finset.Icc 2 ⌊exp b⌋₊,
    (Ici (log n)).indicator (fun _ => c n) t) ?_ (fun t ht => (partial_eq ht.2 c).symm)
      measurableSet_Ioc
  exact integrable_finsetSum _ fun n _ =>
    (integrableOn_const measure_Ioc_lt_top.ne).indicator measurableSet_Ici

/-- Partial summation on a logarithmic scale, with a right closed cutoff. -/
theorem partial_summation (c : ℕ → ℝ) {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (-(g x)) x) (hg : ContinuousOn g (Icc a b)) :
    logSum (fun n => c n * f (log n)) b - logSum (fun n => c n * f (log n)) a =
    logSum c b * f b - logSum c a * f a + ∫ t in a..b, logSum c t * g t := by
  have hi : IntegrableOn g (Ioc a b) := hg.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hx : (∫ t in a..b, logSum c t * g t) =
      ∑ n ∈ Finset.Icc 2 ⌊exp b⌋₊, c n * (f (max a (log n)) - f b) := by
    rw [intervalIntegral.integral_of_le hab]
    calc
      _ = ∫ t in Ioc a b, ∑ n ∈ Finset.Icc 2 ⌊exp b⌋₊,
          c n * (Ici (log n)).indicator g t := by
            refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
            rw [partial_eq ht.2,Finset.sum_mul]
            refine Finset.sum_congr rfl fun n _ => ?_
            simp only [Set.indicator]; split <;> simp
      _ = _ := by
        rw [integral_finsetSum _ (fun n _ => (hi.indicator measurableSet_Ici).const_mul (c n))]
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [integral_const_mul, setIntegral_indicator measurableSet_Ici,
          setIntegral_congr_set (EventuallyEqSet.inter (show Ioc a b =ᵐ[volume] Ioc a b from by rfl)
            (Ioi_ae_eq_Ici.symm)), Ioc_inter_Ioi]
        have hn' := Finset.mem_Icc.mp hn
        have hm := max_le hab ((cutoff n hn'.1 b).mp hn'.2)
        have hh : Icc (max a (log n)) b ⊆ Icc a b := Icc_subset_Icc (le_max_left ..) le_rfl
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := max a (log n)) (b := b)
          (f := f) (f' := fun x => -g x)
          (by rw [uIcc_of_le hm]; exact fun x hx => hf x (hh hx))
          ((hg.mono hh).neg.intervalIntegrable_of_Icc hm)
        rw [intervalIntegral.integral_neg,intervalIntegral.integral_of_le hm] at h
        congr 1
        linarith
  rw [hx,partial_eq hab (fun n => c n * f (log n)),partial_eq hab c]
  unfold logSum steps
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rcases le_total (log n) a with h | h
  · simp only [max_eq_left h, indicator_of_mem (mem_Ici.mpr h)]
    ring
  · by_cases he : log n = a
    · simp only [he,max_self,indicator_of_mem (mem_Ici.mpr le_rfl)]; ring
    · have hn : a ∉ Ici (log n) := not_le.mpr (h.lt_of_ne (Ne.symm he))
      simp only [max_eq_right h,indicator_of_notMem hn]; ring

end PrimeBands
