module

public import MockCoefficients.JetFraction

@[expose] public section
noncomputable section
namespace MockCoefficients
open Finset Function


namespace Jet
open Complex Projection Filter
open scoped ComplexConjugate Topology ContDiff Classical

variable {a b c d z : ℂ} {F : ℂ → ℂ}

theorem frac_near (hz : lin c d z ≠ 0) : ∀ᶠ u in 𝓝 z, lin c d u ≠ 0 :=
  (lin_deriv c d z).continuousAt.eventually_ne hz

theorem frac_smooth (hz : lin c d z ≠ 0) : ContDiffAt ℝ ∞ (frac a b c d) z :=
  by
    have hh : ContDiffAt ℂ ∞ (frac a b c d) z := by
      unfold frac lin
      unfold lin at hz
      fun_prop (disch := assumption)
    exact hh.restrict_scalars ℝ

/-- Simultaneous covariance of the Taylor section and Bol's operator.
The proof needs real smoothness of F, including for negative starting weight. -/
theorem bol_identity (r : ℕ) (h : a*d-b*c = 1) (hz : lin c d z ≠ 0)
    (hf : ContDiffAt ℝ ∞ F (frac a b c d z)) :
    (∀ x, lin c d x ≠ 0 →
      sectionAt (pull (weight c d r) (frac a b c d) F) r x z =
        lin c d x ^ r * sectionAt F r (frac a b c d x) (frac a b c d z)) ∧
    bol r (pull (weight c d r) (frac a b c d) F) z =
      bol r F (frac a b c d z) / lin c d z ^ (r+2) := by
  let P := approx F r (frac a b c d z)
  have hd : P.natDegree ≤ r := approx_degree _ _ _
  have ht : ContDiffAt ℝ ∞ (weight c d r) z := (lin_smooth c d z).pow r
  have hc : ∀ᶠ u in 𝓝 z, DifferentiableAt ℂ (frac a b c d) u :=
    (frac_near hz).mono fun _ hu => (frac_deriv h hu).differentiableAt
  obtain ⟨hs,he⟩ := transfer ht (frac_smooth hz) hc hf _ (lift_degree a b c d r P)
    ((frac_near hz).mono fun _ hu => (lift_eval hd hu).symm)
  constructor
  · intro x hx
    rw [hs,lift_eval hd hx]
    exact congrArg (weight c d r x * ·) (approx_eval F r _ _)
  · rw [bol,bol,he,dz_holo (frac_deriv h hz).differentiableAt,(frac_deriv h hz).deriv,weight,
      inv_pow,← pow_mul,show 2*(r+1) = r+(r+2) by omega,pow_add]
    have hn := scale_ne
    field_simp

end Jet

end MockCoefficients
