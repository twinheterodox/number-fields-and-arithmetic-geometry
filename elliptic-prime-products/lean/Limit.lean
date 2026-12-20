module

public import Size
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

@[expose] public section
noncomputable section
namespace PrimeBands
open Real Set MeasureTheory Filter
open scoped Topology

private theorem geometric_limit {F : ℕ → ℝ → ℝ} {a b : ℝ}
    (h : ∀ n, SqBound (fun t => F (n+1) t - F n t) a b ((((1:ℝ)/2)^n)^3)) :
    ∀ᵐ t ∂volume.restrict (Ioc a b),
      Tendsto (fun n => F n t) atTop (𝓝 (liminf (fun n => F n t) atTop)) := by
  let μ := volume.restrict (Ioc a b)
  let v := fun n : ℕ => ((1:ℝ)/2)^n
  let bad := fun n => {t | v n ≤ |F (n+1) t - F n t|}
  have hv (n) : 0 < v n := by unfold v; positivity
  have hb (n : ℕ) : μ (bad n) ≤ ENNReal.ofReal (v n) := by
    obtain ⟨hi,hi'⟩ := h n
    have hn := hv n
    refine ((hi.const_mul ((v n)^2)⁻¹).measure_le_integral
      (Eventually.of_forall fun _ => by dsimp; positivity) ?_).trans ?_
    · intro t ht
      change 1 ≤ (v n ^ 2)⁻¹ * (F (n+1) t - F n t)^2
      rw [le_inv_mul_iff₀ (by positivity : 0 < v n^2),mul_one,← sq_abs (F (n+1) t - F n t)]
      exact pow_le_pow_left₀ hn.le ht 2
    · rw [integral_const_mul]
      apply ENNReal.ofReal_le_ofReal
      rw [inv_mul_le_iff₀ (by positivity : 0 < v n^2)]
      exact hi'.trans (le_of_eq (by change v n^3 = _; ring))
  have hs : Summable v := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hμ : (∑' n, μ (bad n)) ≠ ⊤ := by
    apply ne_of_lt
    refine (tsum_le_tsum (g := fun n => ENNReal.ofReal (v n)) hb).trans_lt ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => (hv n).le) hs]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_eventually_notMem hμ] with t ht
  have hc : CauchySeq (fun n => F n t) := by
    apply cauchySeq_of_summable_dist
    apply Summable.of_norm_bounded_eventually hs
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [ht] with n hn
    rw [norm_eq_abs,abs_of_nonneg dist_nonneg,dist_comm,Real.dist_eq]
    exact (lt_of_not_ge hn).le
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hc
  rw [hx.liminf_eq]
  exact hx

private theorem sq_fatou {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {a b C : ℝ}
    (hc : 0 ≤ C) (hm : ∀ n, Measurable (F n)) (hf : Measurable f)
    (hlim : ∀ᵐ t ∂volume.restrict (Ioc a b), Tendsto (fun n => F n t) atTop (𝓝 (f t)))
    (hb : ∀ᶠ n in atTop, SqBound (F n) a b C) : SqBound f a b C := by
  let μ := volume.restrict (Ioc a b)
  let g := fun n t => ENNReal.ofReal ((F n t)^2)
  have h1 : (∫⁻ t, ENNReal.ofReal ((f t)^2) ∂μ) ≤ ENNReal.ofReal C := by
    have he : (fun t => ENNReal.ofReal ((f t)^2)) =ᵐ[μ] fun t => liminf (fun n => g n t) atTop := by
      filter_upwards [hlim] with t ht
      exact ((ENNReal.continuous_ofReal.continuousAt.tendsto.comp (ht.pow 2)).liminf_eq).symm
    rw [lintegral_congr_ae he]
    refine (lintegral_liminf_le (f := g) (fun n => by unfold g; fun_prop)).trans ?_
    refine liminf_le_of_frequently_le ?_
    apply Eventually.frequently
    filter_upwards [hb] with n hn
    unfold g μ
    rw [← ofReal_integral_eq_lintegral_ofReal hn.1 (Eventually.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hn.2
  have h0 : 0 ≤ᵐ[μ] fun t => (f t)^2 := Eventually.of_forall fun _ => sq_nonneg _
  have hi : Integrable (fun t => (f t)^2) μ :=
    ⟨(hf.pow_const 2).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal h0).mpr (h1.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi h0] at h1
  exact ⟨hi,(ENNReal.ofReal_le_ofReal_iff hc).mp h1⟩

namespace Counts

variable {γ : ℕ → ℝ} (Z : Counts γ)

def Series (U : ℝ → ℝ) : Prop :=
  Measurable U ∧ ∀ R ≥ (1:ℝ), UnitBound (fun y => U y - truncation γ (Z.J R) y)
    (Z.tailConstant * R^2 / exp R)

theorem series_exists : ∃ U, Z.Series U := by
  have ht := (tail_tends Z.tailConstant).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h (n : ℕ) : ∀ᶠ k : ℕ in atTop, 1 ≤ (k:ℝ) ∧
      Z.tailConstant*(k:ℝ)^2 / exp k ≤ (((1:ℝ)/2)^n)^3 := by
    filter_upwards [eventually_ge_atTop 1,
      ht.eventually (gt_mem_nhds (by positivity : 0 < (((1:ℝ)/2)^n)^3))] with k hk hk'
    exact ⟨by exact_mod_cast hk,hk'.le⟩
  obtain ⟨φ,hφ,hv⟩ := extraction_forall_of_eventually h
  let F := fun n => truncation γ (Z.J (φ n))
  have hm (n) : Measurable (F n) := by unfold F truncation wave; fun_prop
  let U := fun x => liminf (fun n => F n x) atTop
  have hu : Measurable U := Measurable.liminf hm
  refine ⟨U,hu,?_⟩
  intro R hR a b hab
  have hlim : ∀ᵐ t ∂volume.restrict (Ioc a b), Tendsto (fun n => F n t) atTop (𝓝 (U t)) := by
    apply geometric_limit
    intro n
    exact ((Z.difference (hv n).1 (Nat.cast_le.mpr (hφ.monotone (Nat.le_succ n)))).mono
      (hv n).2) a b hab
  have := Z.tailConstant_nonneg
  refine sq_fatou (F := fun n t => F n t - truncation γ (Z.J R) t) (by positivity)
    (fun _ => by unfold truncation wave; fun_prop) (by unfold truncation wave; fun_prop) ?_ ?_
  · filter_upwards [hlim] with t ht'
    exact ht'.sub_const _
  · filter_upwards [(tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).eventually
      (eventually_ge_atTop R)] with n hn
    exact Z.difference hR hn a b hab

end Counts
end PrimeBands
