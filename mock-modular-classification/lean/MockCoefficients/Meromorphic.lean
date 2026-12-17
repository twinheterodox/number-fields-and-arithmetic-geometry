module

public import MockCoefficients.OrbitCusp
public import Mathlib.Analysis.Meromorphic.Order

@[expose] public section
noncomputable section
namespace MockCoefficients
open Function


namespace Arcs
open Complex Filter MeasureTheory Set
open UpperHalfPlane hiding I
open scoped Matrix Modular MatrixGroups ModularForm Topology Classical

/-- The slash transform is a meromorphic germ in a local parameter. -/
def AtCuspMeromorphic (f : ℍ → ℂ) :=
  ∃ w : ℝ, 0 < w ∧ ∃ F : ℂ → ℂ, MeromorphicAt F 0 ∧
    ∀ᶠ z in atImInfty, f z = F (Periodic.qParam w z)

theorem clear_germ {F : ℂ → ℂ} (h : MeromorphicAt F 0) :
    ∃ (m : ℕ) (B : ℂ → ℂ), AnalyticAt ℂ B 0 ∧ (0 < m → B 0 ≠ 0) ∧
      ∀ᶠ q in 𝓝[≠] (0:ℂ), q ^ m * F q = B q := by
  by_cases e : meromorphicOrderAt F 0 = ⊤
  · refine ⟨0,fun _ => 0,analyticAt_const,by simp,?_⟩
    filter_upwards [meromorphicOrderAt_eq_top_iff.mp e] with q hq
    simp [hq]
  obtain ⟨n,hn⟩ := WithTop.ne_top_iff_exists.mp e
  obtain ⟨B,hB,hb,he⟩ := (meromorphicOrderAt_eq_int_iff h).mp hn.symm
  cases n with
  | ofNat n =>
    refine ⟨0,fun q => q ^ n * B q,(analyticAt_id.pow n).mul hB,by simp,?_⟩
    filter_upwards [he] with q hq
    simpa using hq
  | negSucc n =>
    refine ⟨n+1,B,hB,fun _ => hb,?_⟩
    filter_upwards [he,self_mem_nhdsWithin] with q hq hne
    have hnq : q ≠ 0 := hne
    rw [hq,sub_zero,smul_eq_mul,zpow_negSucc,← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ hnq),one_mul]

theorem AtCuspMeromorphic.rate {f : ℍ → ℂ} (h : AtCuspMeromorphic f) :
    ∃ u : ℝ, 0 ≤ u ∧ ∃ a : ℂ, (0 < u → a ≠ 0) ∧
      Tendsto (fun z : ℍ => f z * Complex.exp (I * u * (z:ℂ))) atImInfty (𝓝 a) := by
  obtain ⟨w,hw,F,hF,hf⟩ := h
  obtain ⟨m,B,hB,hb,he⟩ := clear_germ hF
  refine ⟨2 * Real.pi * m / w,by positivity,B 0,fun hu => hb ?_,?_⟩
  · by_contra! hn
    simp [Nat.eq_zero_of_le_zero hn] at hu
  have ht := qParam_tendsto_atImInfty hw
  have hp : Tendsto (fun z : ℍ => Periodic.qParam w z) atImInfty (𝓝[≠] (0:ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall fun z => Periodic.qParam_ne_zero _⟩
  apply (hB.continuousAt.tendsto.comp ht).congr'
  filter_upwards [hf,hp.eventually he] with z hz heq
  rw [comp_apply,← heq,hz,mul_comm]
  congr 1
  rw [Periodic.qParam,← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

end Arcs

end MockCoefficients
