module

public import Limit
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

@[expose] public section
noncomputable section
namespace PrimeBands
open Real MeasureTheory Set Filter
open scoped Topology

private theorem cosTerm_deriv {w : ℝ} (hw : 0 < w) (t : ℝ) :
    HasDerivAt (cosTerm w) (wave w t) t := by
  have hd := ((hasDerivAt_id' t).const_mul w).cos
  unfold cosTerm wave
  convert ((hd.const_sub 1).const_mul 2).div_const (w^2) using 1
  field_simp

theorem UnitBound.small {f : ℝ → ℝ} {a b δ : ℝ} (h : UnitBound f (δ^2))
    (hm : Measurable f) (hd : 0 < δ) (hl : b-a ≤ 1) :
    IntegrableOn f (Ioc a b) ∧ |(∫ t in Ioc a b, f t)| ≤ 2*δ := by
  obtain ⟨hi,hb⟩ := h a b hl
  have hc : IntegrableOn (fun _ : ℝ => δ) (Ioc a b) := integrableOn_const measure_Ioc_lt_top.ne
  have hg : IntegrableOn (fun y => δ + f y^2 / δ) (Ioc a b) := hc.add (hi.div_const δ)
  have hp (y) : ‖f y‖ ≤ δ + f y^2/δ := by
    rw [norm_eq_abs]
    field_simp
    nlinarith [sq_nonneg (δ-|f y|),sq_abs (f y)]
  have hf := hg.mono' hm.aestronglyMeasurable (Eventually.of_forall hp)
  refine ⟨hf,?_⟩
  rw [← norm_eq_abs]
  refine (norm_integral_le_integral_norm f).trans ((integral_mono hf.norm hg hp).trans ?_)
  rw [integral_add hc (hi.div_const δ),setIntegral_const,volume_real_Ioc,integral_div,smul_eq_mul]
  have h' := mul_le_mul_of_nonneg_right (max_le hl zero_le_one) hd.le
  linarith [(div_le_iff₀ hd).mpr (by simpa only [sq] using hb : (∫ t in Ioc a b, f t^2) ≤ δ*δ)]

namespace Counts
variable {γ : ℕ → ℝ} (Z : Counts γ)

include Z in
theorem cos_sum (t : ℝ) : Summable fun i => cosTerm (γ i) t := by
  refine Summable.of_norm_bounded (Z.square_summable.mul_left 4) fun i => ?_
  have hg := Z.pos i
  rw [norm_eq_abs,cosTerm,abs_of_nonneg (div_nonneg (mul_nonneg (by norm_num)
    (sub_nonneg.mpr (cos_le_one _))) (sq_nonneg _)),← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (by linarith [neg_one_le_cos (γ i*t)]) (sq_nonneg _)

include Z in
theorem bounded_primitive :
    ∀ t, |integrated γ t| ≤ ∑' i, 4*(1/(γ i)^2) := by
  intro t
  rw [integrated,← norm_eq_abs]
  refine (norm_tsum_le_tsum_norm (Z.cos_sum t).norm).trans ?_
  refine (Z.cos_sum t).norm.tsum_le_tsum ?_ (Z.square_summable.mul_left 4)
  intro i
  rw [norm_eq_abs,cosTerm,abs_of_nonneg (div_nonneg (mul_nonneg (by norm_num)
    (sub_nonneg.mpr (cos_le_one _))) (sq_nonneg _)),← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (by linarith [neg_one_le_cos (γ i*t)]) (sq_nonneg _)

variable {Z} {U : ℝ → ℝ}

theorem Series.local_integral (h : Z.Series U) {a b : ℝ} (hle : a ≤ b) (hl : b-a ≤ 1) :
    IntegrableOn U (Ioc a b) ∧
    (∫ t in Ioc a b, U t) = integrated γ b - integrated γ a := by
  have hx (R : ℝ) : IntegrableOn (truncation γ (Z.J R)) (Ioc a b) :=
    (show Continuous (truncation γ (Z.J R)) by unfold truncation wave; fun_prop).integrableOn_Ioc
  have small (δ : ℝ) (hd : 0 < δ) : ∀ᶠ R in atTop,
      IntegrableOn (fun t => U t - truncation γ (Z.J R) t) (Ioc a b) ∧
      |(∫ t in Ioc a b, U t - truncation γ (Z.J R) t)| ≤ 2*δ := by
    filter_upwards [eventually_ge_atTop 1,(tail_tends Z.tailConstant).eventually
      (gt_mem_nhds (by positivity : 0 < δ^2))] with R hr hr'
    have hm := h.1
    exact ((h.2 R hr).mono hr'.le).small (by unfold truncation wave; fun_prop) hd hl
  obtain ⟨R,hi,_⟩ := (small 1 one_pos).exists
  have hu : IntegrableOn U (Ioc a b) := by
    simpa only [Pi.add_def,sub_add_cancel] using hi.add (hx R)
  have hlim : Tendsto (fun r => ∑ i ∈ Z.J r, (cosTerm (γ i) b - cosTerm (γ i) a))
      atTop (𝓝 (integrated γ b - integrated γ a)) :=
    ((Z.cos_sum b).hasSum.sub (Z.cos_sum a).hasSum).comp Z.cofinal
  refine ⟨hu,tendsto_nhds_unique ?_ hlim⟩
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [small (ε/3) (by positivity)] with r hr
  have hi' (i : ℕ) (_ : i ∈ Z.J r) : IntegrableOn (wave (γ i)) (Ioc a b) :=
    (show Continuous (wave (γ i)) by unfold wave; fun_prop).integrableOn_Ioc
  have eq : (∫ t in Ioc a b, truncation γ (Z.J r) t) =
      ∑ i ∈ Z.J r, (cosTerm (γ i) b - cosTerm (γ i) a) := by
    rw [show truncation γ (Z.J r) = fun t => ∑ i ∈ Z.J r, wave (γ i) t by rfl, integral_finsetSum _ hi']
    refine Finset.sum_congr rfl fun i hi'' => ?_
    rw [← intervalIntegral.integral_of_le hle]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => cosTerm_deriv (Z.pos i) t)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mpr (hi' i hi''))
  rw [dist_eq,abs_sub_comm,← eq,← integral_sub hu (hx r)]
  exact hr.2.trans_lt (by linarith)

theorem Series.locally (h : Z.Series U) : LocallyIntegrable U volume := by
  intro x
  exact ⟨Ioc (x-1/2) (x+1/2),Ioc_mem_nhds (by linarith) (by linarith),
    (h.local_integral (by linarith) (by linarith)).1⟩

theorem Series.integral (h : Z.Series U) (a b : ℝ) :
    (∫ t in a..b, U t) = integrated γ b - integrated γ a := by
  have step (x y : ℝ) (hxy : x ≤ y) (hl : y-x ≤ 1) :
      (∫ t in x..y, U t) = integrated γ y - integrated γ x := by
    rw [intervalIntegral.integral_of_le hxy]
    exact (h.local_integral hxy hl).2
  have pos (x y : ℝ) (hxy : x ≤ y) :
      (∫ t in x..y, U t) = integrated γ y - integrated γ x := by
    obtain ⟨n,hn⟩ := exists_nat_gt (y-x)
    induction n generalizing y with
    | zero => exact step x y hxy (by push_cast at hn; linarith)
    | succ n ih =>
      by_cases hle : y-x ≤ 1
      · exact step x y hxy hle
      have h1 : x ≤ y-1 := by linarith
      have h2 : y-1 ≤ y := by linarith
      have hi (u v : ℝ) : IntervalIntegrable U volume u v :=
        intervalIntegrable_iff.mpr
          ((h.locally.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi x (y-1)) (hi (y-1) y),
        ih _ h1 (by push_cast at hn; linarith), step _ _ h2 (by linarith)]
      ring
  rcases le_total a b with hab | hab
  · exact pos a b hab
  · rw [intervalIntegral.integral_symm,pos b a hab,neg_sub]

theorem Series.derivative (h : Z.Series U) :
    ∀ᵐ t, HasDerivAt (integrated γ) (U t) t := by
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral h.locally] with t ht
  have he : (fun x => ∫ y in (0:ℝ)..x, U y) = integrated γ := by
    ext x
    rw [h.integral]
    simp [integrated,cosTerm]
  simpa only [he] using ht 0

theorem Series.unit (h : Z.Series U) : ∃ A : ℝ, 0 ≤ A ∧ UnitBound U A := by
  let V := truncation γ (Z.J 1)
  let B := ∑ i ∈ Z.J 1, 2/γ i
  have hv (t) : |V t| ≤ B := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [wave,abs_div,abs_mul,abs_of_pos (Z.pos i),abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by norm_num) (abs_sin_le_one _))
      (Z.pos i).le
  have hv' : UnitBound V (B^2) := by
    intro a b hl
    have hi : IntegrableOn (fun t => V t ^2) (Ioc a b) :=
      (show Continuous (fun t => V t^2) by unfold V truncation wave; fun_prop).integrableOn_Ioc
    have hc : IntegrableOn (fun _ : ℝ => B^2) (Ioc a b) := integrableOn_const measure_Ioc_lt_top.ne
    refine ⟨hi,(integral_mono hi hc (fun t => ?_)).trans ?_⟩
    · simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hv t) 2
    · rw [setIntegral_const,volume_real_Ioc,smul_eq_mul]
      exact mul_le_of_le_one_left (sq_nonneg _) (max_le hl zero_le_one)
  have := Z.tailConstant_nonneg
  refine ⟨_,?_,(h.2 1 le_rfl).combine hv' h.1 ?_⟩
  · positivity
  · intro t
    change U t ^ 2 ≤ 2 * ((U t - V t)^2 + V t^2)
    nlinarith [sq_nonneg (U t - 2 * V t)]

end Counts
end PrimeBands
