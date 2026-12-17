module

public import MockCoefficients.WeightedChain

@[expose] public section
noncomputable section
namespace MockCoefficients
open Finset Function


namespace Jet
open Complex Projection Filter
open scoped ComplexConjugate Topology ContDiff Classical

open Polynomial
variable {F A φ : ℂ → ℂ} {z : ℂ} {r : ℕ}

theorem poly_smooth (p : ℂ[X]) (z : ℂ) :
    ContDiffAt ℝ ∞ (fun u => p.eval u) z := by
  have h : Differentiable ℂ (fun u => p.eval u) := fun x => (p.hasDerivAt x).differentiableAt
  exact (h.analyticAt z).contDiffAt.restrict_scalars ℝ

/-- After subtracting the Taylor polynomial at the image point, only the
highest derivative contributes through order r+1. -/
theorem remainder (ha : ContDiffAt ℝ ∞ A z) (hp : ContDiffAt ℝ ∞ φ z)
    (hc : ∀ᶠ u in 𝓝 z, DifferentiableAt ℂ φ u)
    (hf : ContDiffAt ℝ ∞ F (φ z)) {n : ℕ} (hn : n ≤ r+1) :
    dz^[n] (pull A φ F) z -
      dz^[n] (pull A φ (fun u => (approx F r (φ z)).eval u)) z =
    A z * (dz φ z)^n *
      (dz^[n] F (φ z) - dz^[n] (fun u => (approx F r (φ z)).eval u) (φ z)) := by
  let P := fun u => (approx F r (φ z)).eval u
  have hs : ContDiffAt ℝ ∞ P (φ z) := poly_smooth _ _
  have hv (j : ℕ) (hj : j < n) : dz^[j] (F-P) (φ z) = 0 := by
    rw [iter_sub hf hs]
    exact sub_eq_zero.mpr (approx_matches F (φ z) (j := j) (r := r) (by omega)).symm
  have he : pull A φ (F-P) = pull A φ F - pull A φ P :=
    funext fun u => mul_sub _ _ _
  have hl := leading (n := n) ha hp hc (F := F-P) (hf.sub hs) hv
  have h₁ : ContDiffAt ℝ ∞ (pull A φ F) z := ha.mul (hf.comp z hp)
  have h₂ : ContDiffAt ℝ ∞ (pull A φ P) z := ha.mul (hs.comp z hp)
  rw [he,iter_sub h₁ h₂,iter_sub hf hs] at hl
  exact hl

theorem transfer (ha : ContDiffAt ℝ ∞ A z) (hp : ContDiffAt ℝ ∞ φ z)
    (hc : ∀ᶠ u in 𝓝 z, DifferentiableAt ℂ φ u) (hf : ContDiffAt ℝ ∞ F (φ z))
    (p : ℂ[X]) (hd : p.natDegree ≤ r)
    (he : pull A φ (fun u => (approx F r (φ z)).eval u) =ᶠ[𝓝 z] (fun u => p.eval u)) :
    (∀ x, sectionAt (pull A φ F) r x z = p.eval x) ∧
    dz^[r+1] (pull A φ F) z = A z * (dz φ z)^(r+1) * dz^[r+1] F (φ z) := by
  constructor
  · intro x
    rw [← polynomial_section hd z]
    refine sum_congr rfl fun i hi => ?_
    have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
    have h := remainder ha hp hc hf (r := r) (n := i) (by omega)
    rw [approx_matches _ _ hi',sub_self,mul_zero,(iter_congr he i).eq_of_nhds] at h
    rw [term,term,sub_eq_zero.mp h]
  · have h := remainder ha hp hc hf (r := r) (n := r+1) le_rfl
    rw [(iter_congr he _).eq_of_nhds,polynomial_next hd,polynomial_next (approx_degree _ _ _),
      sub_zero,sub_zero] at h
    exact h

end Jet

end MockCoefficients
