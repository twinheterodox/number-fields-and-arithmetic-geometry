module
public import Family
@[expose] public section
noncomputable section
namespace PrimeBands
open Real Filter Set

private theorem crossing_count {n : ℕ} (F : Fin n → Inputs)
    {η : ℝ} (he : 0 < η) (he' : η ≤ 1/4) :
    ∀ᶠ X : ℝ in atTop, ∃ t : ℝ, ∃ Q : Finset ℕ, Crossings F X η t Q := by
  obtain ⟨a,ha,h⟩ := family F he he'
  apply change_scale
  filter_upwards [h,grows (32^3/a) 1 one_pos] with L hall hc
  rw [one_mul,pow_one,div_mul_eq_mul_div,div_le_iff₀ ha,mul_comm (exp L)] at hc
  obtain ⟨t,_,_,Q,hQ,_⟩ := hall 32 le_rfl (by push_cast; exact hc)
  exact ⟨t,Q,hQ⟩

/-- Theorem 1. The first clause gives the quantitative search result.
The second allows arbitrarily large pairs with an arbitrarily small gap
and relative error, on both sides for every curve at once. -/
theorem simultaneous_crossings {n : ℕ} (F : Fin n → Inputs) :
    ∀ η : ℝ, 0 < η → η ≤ 1/4 →
      (∀ᶠ X : ℝ in atTop, ∃ t : ℝ, ∃ Q : Finset ℕ, Crossings F X η t Q) ∧
      ∀ A : ℝ, ∃ x y : ℝ, A < x ∧ x < y ∧ y/x-1 ≤ η ∧
        ∀ i, Cross (F i).R false x η ∧ Cross (F i).R true y η := by
  intro η he he'
  have h := crossing_count F he he'
  refine ⟨h,?_⟩
  intro A
  have ht := tendsto_exp_atTop.comp (tendsto_exp_atTop.comp tendsto_exp_atTop)
  obtain ⟨L,⟨t,Q,hQ⟩,ha,hg⟩ := ((ht.eventually h).and ((eventually_gt_atTop (2*A+2)).and
    (grows (8/η) 6 one_pos))).exists
  simp only [Function.comp_apply,Crossings,Triple,log_exp,← exp_half] at hQ
  have hm : 0 < (Q.card:ℝ) := (exp_pos _).trans_le hQ.2.1
  obtain ⟨q,hq⟩ := Finset.card_pos.mp (by exact_mod_cast hm : 0 < Q.card)
  obtain ⟨_,hmin,hlt,_,hgap,hcross⟩ := hQ.2.2 q hq
  rw [one_mul,div_mul_eq_mul_div,div_le_iff₀ he,mul_comm (exp L)] at hg
  refine ⟨exp (q-t),exp (q+t),?_,hlt,hgap.trans ((div_le_iff₀ (exp_pos _)).mpr hg),?_⟩
  · linarith [add_one_le_exp L,add_one_le_exp (exp L/2),add_one_le_exp (exp (exp L/2)),
      exp_pos L]
  intro i
  simpa only [orient,Bool.false_eq_true,ite_false,ite_true,← sub_eq_add_neg] using
    And.intro (hcross i false) (hcross i true)

end PrimeBands
