module
public import Weighted

@[expose] public section
noncomputable section
namespace PrimeBands
open MeasureTheory Set Filter Real
open scoped Topology ENNReal

theorem small_outside {S : Set ℝ} (hs : MeasurableSet S) (hs' : volume S < ⊤)
    {U : ℝ → ℝ} {A : ℝ} (ha : 0 ≤ A) (hu : UnitBound U A)
    {P : ℝ → Prop} (hp : ∀ᵐ t, P t) (Y : ℝ) :
    ∃ t ≥ Y, t ∉ S ∧ P t ∧ |U t| ≤ 2*(A+1) := by
  let F := fun x : ℝ => S ∩ Ioi x
  have hi : (⋂ x, F x) = ∅ := by
    ext x
    simp only [F,mem_iInter,mem_inter_iff,mem_Ioi,notMem_empty,iff_false]
    exact fun h => lt_irrefl _ (h x).2
  have h := tendsto_measure_iInter_atTop (μ := volume) (s := F)
    (fun _ => (hs.inter measurableSet_Ioi).nullMeasurableSet)
    (fun _ _ h => inter_subset_inter_right _ (Ioi_subset_Ioi h))
    ⟨0,((measure_mono inter_subset_left).trans_lt hs').ne⟩
  rw [hi,measure_empty] at h
  obtain ⟨x,hx,hx'⟩ := ((eventually_ge_atTop Y).and
    (h.eventually (gt_mem_nhds (by positivity : (0:ℝ≥0∞) < ENNReal.ofReal (1/4))))).exists
  let μ := volume.restrict (Ioc x (x+1))
  have hf : μ S ≤ ENNReal.ofReal (1/4) := by
    unfold μ; rw [Measure.restrict_apply hs]
    exact (measure_mono (inter_subset_inter_right _ Ioc_subset_Ioi_self)).trans (le_of_lt hx')
  obtain ⟨hu₁,hu₂⟩ := hu x (x+1) (by linarith)
  let G := {t | 1 ≤ (4*(A+1))⁻¹ * U t ^ 2}
  have hg : μ G ≤ ENNReal.ofReal (1/4) := by
    refine ((hu₁.const_mul (4*(A+1))⁻¹).measure_le_integral
      (Eventually.of_forall fun _ => by dsimp; positivity) (fun _ h => h)).trans ?_
    rw [integral_const_mul]
    apply ENNReal.ofReal_le_ofReal
    refine (mul_le_mul_of_nonneg_left hu₂ (by positivity : 0 ≤ (4*(A+1))⁻¹)).trans ?_
    rw [inv_mul_eq_div]; field_simp; linarith
  by_contra! hbad
  have hsub : univ ≤ᵐ[μ] S ∪ G := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae hp] with t ht hp' _
    by_cases ht' : t ∈ S
    · exact Or.inl ht'
    right
    have hh := hbad t (hx.trans ht.1.le) ht' hp'
    change 1 ≤ (4*(A+1))⁻¹ * U t ^ 2
    rw [inv_mul_eq_div,le_div_iff₀ (by positivity)]
    nlinarith [sq_abs (U t)]
  have ht := (measure_mono_ae hsub).trans ((measure_union_le _ _).trans (add_le_add hf hg))
  rw [Measure.restrict_apply_univ,Real.volume_Ioc,← ENNReal.ofReal_add (by norm_num)
    (by norm_num),ENNReal.ofReal_le_ofReal_iff (by norm_num)] at ht
  linarith

theorem identify {R U : ℝ → ℝ} {A K : ℝ} (h : OffExceptional R)
    (ha : 0 ≤ A) (hu : UnitBound U A) (a : ℝ) (w : ℝ)
    (he : ∀ᵐ b : ℝ, a ≤ b → |log (R (exp b)) - U b/b - w| ≤ K) : |w| ≤ K := by
  obtain ⟨S,hs,hs',ht⟩ := h
  have hl := ht.log (by norm_num : (1:ℝ) ≠ 0)
  rw [log_one] at hl
  apply le_of_forall_pos_le_add
  intro ε hε
  have hl' := (Metric.tendsto_nhds.mp hl (ε/2) (by positivity))
  rw [eventually_inf_principal] at hl'
  obtain ⟨Y,hY⟩ := eventually_atTop.1 hl'
  obtain ⟨b,hb,hb',hp,hm⟩ := small_outside hs hs' ha hu he
    (max a (max Y (4*(A+1)/ε)))
  obtain ⟨hab,hb⟩ := max_le_iff.mp hb
  obtain ⟨hy,hb⟩ := max_le_iff.mp hb
  have hb0 : 0 < b := lt_of_lt_of_le (by positivity) hb
  have h₁ := hY b hy hb'
  rw [Real.dist_eq,sub_zero] at h₁
  have h₂ : |U b / b| ≤ ε/2 := by
    rw [abs_div,abs_of_pos hb0,div_le_iff₀ hb0]
    rw [div_le_iff₀ hε] at hb
    nlinarith
  have h₃ := abs_sub_le (0:ℝ) (log (R (exp b)) - U b/b) w
  simp only [zero_sub,abs_neg] at h₃
  linarith [hp hab,abs_sub (log (R (exp b))) (U b/b)]

end PrimeBands
