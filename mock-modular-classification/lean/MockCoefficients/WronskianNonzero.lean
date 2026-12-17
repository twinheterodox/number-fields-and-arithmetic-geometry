module

public import MockCoefficients.WronskianIndependent

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Wronskian
open Finset Function
open scoped Classical

open Filter Metric
open scoped Topology
variable {n : ℕ} {U : Set ℂ}

theorem first_nonzero {f : Fin (n+1) → ℂ → ℂ} (h : Independent U f) :
    ∃ z ∈ U, f 0 z ≠ 0 := by
  by_contra! hz
  have he := h (fun i => if i = 0 then 1 else 0) (by
    intro z hzu
    simp [ite_mul,hz z hzu]) 0
  simp at he

theorem determinant_nonzero {f : Fin n → ℂ → ℂ} (hu : U.Nonempty)
    (hU : IsOpen U) (hc : IsPreconnected U)
    (hf : ∀ i, AnalyticOnNhd ℂ (f i) U) (h : Independent U f) :
    ∃ z ∈ U, determinant f z ≠ 0 := by
  induction n generalizing U with
  | zero =>
    obtain ⟨z,hz⟩ := hu
    exact ⟨z,hz,by simp [determinant]⟩
  | succ n ih =>
    obtain ⟨z,hz,h₀⟩ := first_nonzero h
    have he : ∀ᶠ x in 𝓝 z, x ∈ U ∧ f 0 x ≠ 0 :=
      (show ∀ᶠ x in 𝓝 z, x ∈ U from hU.mem_nhds hz).and
        ((hf 0 z hz).continuousAt.eventually_ne h₀)
    obtain ⟨δ,hδ,hB⟩ := Metric.eventually_nhds_iff.mp he
    have hsub : ball z δ ⊆ U := fun _ hx => (hB hx).1
    have hn : (ball z δ).Nonempty := ⟨z,mem_ball_self hδ⟩
    have hp := (convex_ball z δ).isPreconnected
    have ha : ∀ i, AnalyticOnNhd ℂ (f i) (ball z δ) := fun i x hx => hf i x (hsub hx)
    have hv : ∀ x ∈ ball z δ, f 0 x ≠ 0 := fun _ hx => (hB hx).2
    have hi := local_independent hU hc hf h hn isOpen_ball hsub
    have hd : ∀ i, AnalyticOnNhd ℂ (reduce f i) (ball z δ) := fun i x hx =>
      (normalize_analytic (fun j => ha j x hx) (hv x hx) i).deriv
    obtain ⟨x,hx,hne⟩ := ih hn isOpen_ball hp hd (reduce_independent isOpen_ball hp ha hi hv)
    refine ⟨x,hsub hx,?_⟩
    rw [reduce_det (fun i => ha i x hx) (hv x hx)]
    exact mul_ne_zero (pow_ne_zero _ (hv x hx)) hne

end Wronskian
end MockCoefficients
