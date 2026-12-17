module

public import MockCoefficients.WronskianReduction
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Analytic.Uniqueness

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Wronskian
open Finset Function
open scoped Classical

open Filter
open scoped Topology
variable {n : ℕ} {U V : Set ℂ}

def Independent (U : Set ℂ) (f : Fin n → ℂ → ℂ) :=
  ∀ c : Fin n → ℂ, (∀ z ∈ U, ∑ i, c i * f i z = 0) → ∀ i, c i = 0

theorem independent_of_li {f : Fin n → ℂ → ℂ}
    (h : LinearIndependent ℂ (fun i (z : U) => f i z)) : Independent U f := by
  intro c hc
  apply Fintype.linearIndependent_iff.mp h c
  funext z
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using hc z z.property

theorem local_independent {f : Fin n → ℂ → ℂ}
    (hU : IsOpen U) (hc : IsPreconnected U)
    (hf : ∀ i, AnalyticOnNhd ℂ (f i) U) (h : Independent U f)
    (hv : V.Nonempty) (hV : IsOpen V) (ht : V ⊆ U) :
    Independent V f := by
  intro c he
  let F := fun x => ∑ i, c i * f i x
  have hd : DifferentiableOn ℂ F U := fun z hz =>
    (DifferentiableAt.fun_sum (u := univ) fun i _ =>
      (hf i z hz).differentiableAt.const_mul (c i)).differentiableWithinAt
  have ha : AnalyticOnNhd ℂ F U := fun _ hz => hd.analyticAt (hU.mem_nhds hz)
  obtain ⟨x,hx⟩ := hv
  have h₀ : F =ᶠ[𝓝 x] 0 := Filter.eventually_of_mem (hV.mem_nhds hx) fun y hy => he y hy
  exact h c fun _ hz => ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc (ht hx) h₀ hz

theorem reduce_independent {f : Fin (n+1) → ℂ → ℂ}
    (hU : IsOpen U) (hc : IsPreconnected U)
    (hf : ∀ i, AnalyticOnNhd ℂ (f i) U) (h : Independent U f)
    (h₀ : ∀ z ∈ U, f 0 z ≠ 0) : Independent U (reduce f) := by
  intro c he
  let F := fun z => ∑ i, c i * normalize f i z
  have hd (z) (hz : z ∈ U) : HasDerivAt F 0 z := by
    rw [← he z hz]
    refine HasDerivAt.fun_sum (u := univ) fun i _ => ?_
    exact (normalize_analytic (fun j => hf j z hz) (h₀ z hz) i).differentiableAt.hasDerivAt.const_mul _
  obtain ⟨a,ha⟩ := hU.exists_is_const_of_deriv_eq_zero hc
    (show DifferentiableOn ℂ F U from fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hd z hz).deriv)
  have rel (z) (hz : z ∈ U) : ∑ i, (Fin.cons (-a) c : Fin (n+1) → ℂ) i * f i z = 0 := by
    have ht := congrArg (fun x => x * f 0 z) (ha z hz)
    simp only [F,normalize,sum_mul,mul_assoc,div_mul_cancel₀ _ (h₀ z hz)] at ht
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,ht,neg_mul,neg_add_cancel]
  exact fun i => by simpa using h _ rel i.succ

end Wronskian
end MockCoefficients
