module
public import Pairs
@[expose] public section
noncomputable section
namespace PrimeBands
open Real Filter Set MeasureTheory
open scoped Topology

theorem family {n : ℕ} (F : Fin n → Inputs) {η : ℝ} (he : 0 < η) (he' : η ≤ 1/4) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ L : ℝ in atTop, ∀ M : ℕ, 32 ≤ M → (M:ℝ)^3*L ≤ a*exp L →
      Both F M (exp (exp (exp L))) η := by
  choose Z hu ha using fun i => (F i).spectrum
  let G := fun i => (F i).ordinates.counts
  let C := max 1 ((∑ i, (G i).cost)/(η/2))
  have hc : 1 ≤ C := le_max_left _ _
  have hc' : 0 < C := by linarith
  have hk : (∑ i, (G i).cost) ≤ η/2*C :=
    (div_le_iff₀' (by positivity : 0 < η/2)).mp (le_max_right _ _)
  let D := ∑ i, (G i).D
  have hd : 0 ≤ D := Finset.sum_nonneg fun i _ => (G i).D_nonneg
  let B := fun i => transferConstant (Z i).A D (Z i).K (F i).curve.rank
  have hb (i) : 0 ≤ B i := by
    have := ha i
    unfold B transferConstant
    positivity
  let b := ∑ i, B i
  have hb' : 0 ≤ b := Finset.sum_nonneg fun i _ => hb i
  obtain ⟨a,ha',hall⟩ := budgets he hc (mul_nonneg hb' hc'.le) n
  refine ⟨a,ha',?_⟩
  filter_upwards [hall,heights hc,centers G hu he he' hc hk,pairs F he he']
    with L h hheight hcent hp M hm hsmall
  obtain ⟨hw,hcost₁,hcost₂,hmargin⟩ := h M hm hsmall
  obtain ⟨hl,ht,_,hn,hu',hh,hs⟩ := hheight
  have hl' : 0 < L := by linarith
  have hr : 1 ≤ log (height C L) := by linarith
  obtain ⟨Q,hcard,hsep,hq⟩ := hcent
  have hbound (i) : B i * eps (height C L)^2 ≤ b*C*L^3/exp L := by
    have hi : B i ≤ b := Finset.single_le_sum (fun j _ => hb j) (Finset.mem_univ i)
    exact (mul_le_mul_of_nonneg_right hi (sq_nonneg _)).trans (height_budget hc hl hb' hr hu')
  obtain ⟨t,h₁,v,h₂,R,hsub,hcount,hlayout,hgood⟩ :=
    joint_readings (fun i => (F i).curve) Z Q (X:=exp (exp (exp L))) ht hr (exp_pos _)
      (fun q m => ⟨(hq q m).1,by rw [log_exp]; exact (hq q m).2.2.1⟩)
      hsep (fun q m => (hq q m).2.2.2) hbound (by positivity) (by omega : 2 ≤ M)
      hw hh hs (by norm_num : (0:ℝ) < 1) (by norm_num : (0:ℝ) < 1/16)
      (by linarith : η ≤ 1) hcost₁ hcost₂ hmargin
  refine ⟨t,v,⟨h₂.1.le,h₂.2⟩,R,hp t h₁ R ?_ ?_,hlayout,fun q m =>
    recover F (hgood q m).2.1 (hgood q m).2.2⟩
  · have he'' : 1/4 ≤ (1-η)^2 := by nlinarith
    have h' := mul_le_mul he'' hcard (by positivity) (sq_nonneg _)
    linarith
  · intro q m
    have h' := (hq q (hsub m)).2
    exact ⟨h'.1,by linarith [h'.2.1],(hgood q m).1⟩

theorem change_scale {P : ℝ → Prop} (h : ∀ᶠ L : ℝ in atTop, P (exp (exp (exp L)))) :
    ∀ᶠ X : ℝ in atTop, P X := by
  filter_upwards [eventually_gt_atTop 0,tendsto_log_atTop.eventually (eventually_gt_atTop 0),
    tendsto_log_atTop.eventually (tendsto_log_atTop.eventually (eventually_gt_atTop 0)),
    tendsto_log_atTop.eventually (tendsto_log_atTop.eventually (tendsto_log_atTop.eventually h))]
    with X hx hy hz h'
  rwa [exp_log hz,exp_log hy,exp_log hx] at h'

/-- Theorem 2, with an arbitrary error and exceptional fraction η and a
common offset and width across all centers, curves, signs and primes. -/
theorem trace_recovery {n : ℕ} (F : Fin n → Inputs) (M : ℝ → ℕ)
    (hg : Tendsto M atTop atTop)
    (hs : Tendsto (fun X => (M X:ℝ)^3*Triple X/log (log X)) atTop (𝓝 0)) :
    ∀ η : ℝ, 0 < η → η ≤ 1/4 → ∀ᶠ X : ℝ in atTop, Both F (M X) X η := by
  intro η he he'
  obtain ⟨a,ha,h⟩ := family F he he'
  apply change_scale
  have ht := tendsto_exp_atTop.comp (tendsto_exp_atTop.comp tendsto_exp_atTop)
  filter_upwards [h,ht.eventually (hg.eventually (eventually_ge_atTop 32)),
    ht.eventually (hs.eventually (gt_mem_nhds ha))] with L hall hm hsmall
  apply hall _ hm
  simp only [Function.comp_apply,Triple,log_exp] at hsmall
  exact (div_lt_iff₀ (exp_pos _)).mp hsmall |>.le

end PrimeBands
