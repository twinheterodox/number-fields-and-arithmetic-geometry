module

public import Coefficient
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section
noncomputable section
namespace PrimeBands
open MeasureTheory Real Filter Set
open scoped Topology

private theorem truncated_integral {γ : ℕ → ℝ} (hg : ∀ i, 0 < γ i)
    {X : ℝ} (hx : 0 < X) (s : Finset ℕ) :
    IntegrableOn (fun x => truncation γ s (log x)) (Ioc X (2*X)) ∧
    (∫ x in Ioc X (2*X), truncation γ s (log x)) =
      X * ∑ i ∈ s, harmonic (γ i) (log X) := by
  have hi (i : ℕ) (_ : i ∈ s) : IntegrableOn (fun y => exp y * wave (γ i) y) (dyad X) :=
    (show Continuous (fun y => exp y * wave (γ i) y) by unfold wave; fun_prop).integrableOn_Ioc
  have h := exp_substitution (fun x => truncation γ s (log x)) hx
  rw [h.1,h.2]
  simp only [truncation,log_exp, Finset.mul_sum]
  exact ⟨integrable_finsetSum s hi,(integral_finsetSum s hi).trans
    (Finset.sum_congr rfl fun i _ => wave_integral (hg i) hx)⟩

private theorem small_average {X δ : ℝ} (hx : 0 < X) (hd : 0 < δ)
    {f : ℝ → ℝ} (hm : Measurable f) (h : UnitBound f (δ^2)) :
    IntegrableOn (fun x => f (log x)) (Ioc X (2*X)) ∧
    |(∫ x in Ioc X (2*X), f (log x))| ≤ 4*X*δ := by
  obtain ⟨hi,hb⟩ := h (log X) (log X+1) (by linarith)
  have hc : IntegrableOn (fun _ : ℝ => δ) (Ioc (log X) (log X+1)) := integrableOn_const
    measure_Ioc_lt_top.ne
  have hg := hc.add (hi.div_const δ)
  have hm' : (∫ y in Ioc (log X) (log X+1), δ + f y^2 / δ) ≤ 2*δ := by
    rw [integral_add hc (hi.div_const δ),setIntegral_const,volume_real_Ioc,integral_div,
      smul_eq_mul,show log X + 1 - log X = 1 by ring,max_eq_left (by norm_num)]
    field_simp
    nlinarith
  rw [show 4*X*δ = 2*X*1*(2*δ) by ring]
  refine dyad_transfer (g := fun y => δ + f y^2 / δ) hx (by fun_prop) zero_le_one hg
    (fun _ => by positivity) hm' (Eventually.of_forall fun y => ?_)
  rw [log_exp,one_mul]
  field_simp
  nlinarith [sq_nonneg (δ-|f y|),sq_abs (f y)]

theorem tail_tends (A : ℝ) : Tendsto (fun R : ℝ => A*R^2/exp R) atTop (𝓝 0) := by
  simpa only [exp_neg,div_eq_mul_inv,mul_assoc,mul_zero] using
    (tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).const_mul A

/-- Passage to the infinite series in the weighted integral, requiring
only local mean square control, including at discontinuities. -/
theorem profile_mean {γ : ℕ → ℝ} {J : ℝ → Finset ℕ} {U : ℝ → ℝ} {A X : ℝ}
    (hg : ∀ i, 0 < γ i) (hs : Summable fun i => 1 / (γ i)^2)
    (hj : Tendsto J atTop atTop) (hu : Measurable U)
    (ht : ∀ᶠ R in atTop, UnitBound (fun y => U y - truncation γ (J R) y) (A*R^2/exp R))
    (hx : 0 < X) :
    IntegrableOn (fun x => U (log x)) (Ioc X (2*X)) ∧
    (∫ x in Ioc X (2*X), U (log x)) = X * correction γ (log X) := by
  have ha (δ : ℝ) (hd : 0 < δ) : ∀ᶠ R in atTop,
      IntegrableOn (fun x => U (log x) - truncation γ (J R) (log x)) (Ioc X (2*X)) ∧
      |(∫ x in Ioc X (2*X), U (log x) - truncation γ (J R) (log x))| ≤ 4*X*δ := by
    filter_upwards [ht,(tail_tends A).eventually (gt_mem_nhds (by positivity : 0 < δ^2))]
      with R hR h
    refine small_average (f := fun y => U y - truncation γ (J R) y) hx hd
      (by unfold truncation wave; fun_prop) ?_
    intro a b hl
    exact ⟨(hR a b hl).1, (hR a b hl).2.trans h.le⟩
  obtain ⟨R,hi,_⟩ := (ha 1 one_pos).exists
  have hi' : IntegrableOn (fun x => U (log x)) (Ioc X (2*X)) := by
    simpa only [Pi.add_def,sub_add_cancel] using hi.add (truncated_integral hg hx (J R)).1
  refine ⟨hi',?_⟩
  have hlim : Tendsto (fun r => X * ∑ i ∈ J r, harmonic (γ i) (log X)) atTop
      (𝓝 (X * correction γ (log X))) :=
    (((harmonic_summable hg hs (log X)).of_abs.hasSum).comp hj).const_mul X
  refine tendsto_nhds_unique ?_ hlim
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [ha (ε/(8*X)) (by positivity)] with r hr
  rw [Real.dist_eq,abs_sub_comm,← (truncated_integral hg hx (J r)).2,
    ← integral_sub hi' (truncated_integral hg hx (J r)).1]
  exact hr.2.trans_lt (by field_simp; linarith)

private theorem linear_remainder {Z : ℝ → ℝ} {L y K v : ℝ} (hL : 0 < L)
    (hy : y ∈ Ioc L (L+1)) (hk : 0 ≤ K) (hz : |Z y - v| ≤ K/y) :
    |fluctuate Z true y - v/L| ≤ (L^2)⁻¹ * (2*major Z y+K) := by
  have hp := hL.trans hy.1
  have hm : |Z y| ≤ major Z y := by
    unfold major
    have he : 1 ≤ exp (|Z y|/y) := one_le_exp_iff.mpr (by positivity)
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans (le_mul_of_one_le_right (by positivity) he)
  have hm' := (abs_nonneg _).trans hm
  have hl : |Z y / y - Z y / L| ≤ major Z y / L^2 := by
    rw [show Z y / y - Z y / L = Z y * (L-y)/(y*L) by field_simp,
      abs_div,abs_mul,abs_of_neg (sub_neg.mpr hy.1),abs_of_pos (by positivity : 0 < y*L)]
    calc
      _ ≤ major Z y * 1 / (L*L) := by gcongr <;> linarith [hy.1,hy.2]
      _ = _ := by ring
  have ht : |fluctuate Z true y - Z y / y| ≤ major Z y / L^2 :=
    (major_controls Z true hp).2.trans (by gcongr; exact hy.1.le)
  have hv : |Z y / L - v / L| ≤ K/L^2 := by
    rw [← sub_div,abs_div,abs_of_pos hL,sq,← div_div]
    exact div_le_div_of_nonneg_right (hz.trans (by gcongr; exact hy.1.le)) hL.le
  rw [inv_mul_eq_div]
  rw [add_div,mul_div_assoc]
  linarith [abs_sub_le (fluctuate Z true y) (Z y/y) (v/L), abs_sub_le (Z y/y) (Z y/L) (v/L)]

/-- The second order dyadic mean. The uniform mean square estimate justifies
the passage from the finite sum to the explicit coefficient. -/
theorem second_mean {R U : ℝ → ℝ} {γ : ℕ → ℝ} {J : ℝ → Finset ℕ} {A B C K : ℝ}
    (hm : Measurable R) (hpos : ∀ x > 1, 0 < R x)
    (hg : ∀ i, 0 < γ i) (hs : Summable fun i => 1 / (γ i)^2)
    (hj : Tendsto J atTop atTop) (hu : Measurable U)
    (ht : ∀ᶠ T in atTop, UnitBound (fun y => U y - truncation γ (J T) y) (A*T^2/exp T))
    (hk : 0 ≤ K) (hsharp : ∀ᵐ y : ℝ, 2 ≤ y → |y*log (R (exp y)) - U y| ≤ K/y)
    (hdec : Decay (fun y => y*log (R (exp y))) B) (hc : 0 ≤ C)
    (hheight : ∀ᶠ y : ℝ in atTop, rootHeight (fun t => t*log (R (exp t))) y ≤ y/2+C) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℝ in atTop, IntegrableOn R (Ioc X (2*X)) ∧
      |(∫ x in Ioc X (2*X), R x) / X - 1 - correction γ (log X) / log X| ≤ D / (log X)^2 := by
  let Z := fun t => t * log (R (exp t))
  have hz : Measurable Z := by unfold Z; fun_prop
  obtain ⟨M,hM,h⟩ := major_moment hz hdec hc hheight (le_refl 1) (by linarith [pi_gt_three])
  simp only [rpow_one] at h
  refine ⟨2*(2*M+K),by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 1,tendsto_log_atTop.eventually h,
    tendsto_log_atTop.eventually (eventually_ge_atTop 2)] with X hx hmaj h2
  have hx' : 0 < X := by linarith
  have hl := log_pos hx
  let f := fun x => R x - 1 - U (log x) / log X
  have hf : Measurable f := by unfold f; fun_prop
  have hpt : ∀ᵐ y ∂volume.restrict (dyad X),
      |f (exp y)| ≤ ((log X)^2)⁻¹ * (2*major Z y + K) := by
    filter_upwards [ae_restrict_mem (s := dyad X) measurableSet_Ioc,ae_restrict_of_ae hsharp]
      with y hy hy'
    have hY := hl.trans hy.1
    unfold f
    rw [log_exp]
    change |signedRatio R true (exp y) - 1 - U y / log X| ≤ _
    rw [signed_eq true hY (hpos _ (one_lt_exp_iff.mpr hY))]
    exact linear_remainder hl (dyad_sub hx' hy) hk (hy' (h2.trans hy.1.le))
  have hi : IntegrableOn (fun _ : ℝ => K) (Ioc (log X) (log X+1)) :=
    integrableOn_const measure_Ioc_lt_top.ne
  have hgi := (hmaj.1.const_mul 2).add hi
  have hgk : (∫ y in Ioc (log X) (log X+1), 2 * major Z y + K) ≤ 2*M+K := by
    rw [integral_add (hmaj.1.const_mul 2) hi,integral_const_mul,setIntegral_const,
      volume_real_Ioc,smul_eq_mul,show log X+1-log X=1 by ring,max_eq_left (by norm_num)]
    linarith [hmaj.2]
  obtain ⟨hfi,hfb⟩ := dyad_transfer (g := fun y => 2 * major Z y + K) hx' hf
    (by positivity : 0 ≤ ((log X)^2)⁻¹) hgi (fun _ => by unfold major; positivity) hgk hpt
  obtain ⟨hui,hue⟩ := profile_mean hg hs hj hu ht hx'
  have hi1 : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioc X (2*X)) :=
    integrableOn_const measure_Ioc_lt_top.ne
  have hri : IntegrableOn R (Ioc X (2*X)) := by
    simpa only [f,Pi.add_def,sub_add_cancel] using (hfi.add (hui.div_const (log X))).add hi1
  refine ⟨hri,?_⟩
  unfold f at hfb
  have hir : IntegrableOn (fun x => R x-1) (Ioc X (2*X)) := hri.sub hi1
  rw [integral_sub hir (hui.div_const (log X)),integral_sub hri hi1,
    integral_div,hue,setIntegral_const,volume_real_Ioc,smul_eq_mul,
    max_eq_left (by linarith)] at hfb
  convert div_le_div_of_nonneg_right hfb hx'.le using 1
  · rw [← show ∀ a : ℝ, |a / X| = |a| / X from fun a => by rw [abs_div, abs_of_pos hx']]
    congr 1
    field_simp
    ring
  · field_simp

end PrimeBands
