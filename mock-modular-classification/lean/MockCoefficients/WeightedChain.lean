module

public import MockCoefficients.JetChain

@[expose] public section
noncomputable section
namespace MockCoefficients
open Finset Function


namespace Jet
open Complex Projection Filter
open scoped ComplexConjugate Topology ContDiff Classical

variable {F A φ : ℂ → ℂ} {z : ℂ}

def pull (A φ F : ℂ → ℂ) (u : ℂ) := A u * F (φ u)

theorem pull_diff (ha : DifferentiableAt ℝ A z) (hp : DifferentiableAt ℂ φ z)
    (hf : DifferentiableAt ℝ F (φ z)) :
    dz (pull A φ F) z =
      (pull (dz A) φ F + pull (fun u => A u * dz φ u) φ (dz F)) z := by
  have he : dz (pull A φ F) z = dz A z * F (φ z) + A z * dz (F ∘ φ) z :=
    diff_mul ha (hf.comp z (hp.restrictScalars ℝ)) _
  rw [he,chain hf hp,Pi.add_apply,pull,pull]
  ring

/-- First possibly nonzero Taylor coefficient of a smooth form pulled back
with a holomorphic change of parameter and a smooth weight. -/
theorem leading {n : ℕ} (ha : ContDiffAt ℝ ∞ A z) (hp : ContDiffAt ℝ ∞ φ z)
    (hc : ∀ᶠ u in 𝓝 z, DifferentiableAt ℂ φ u)
    (hf : ContDiffAt ℝ ∞ F (φ z)) (hv : ∀ j < n, dz^[j] F (φ z) = 0) :
    dz^[n] (pull A φ F) z = A z * (dz φ z)^n * dz^[n] F (φ z) := by
  induction n generalizing A F with
  | zero => simp [pull]
  | succ n ih =>
    have hh := hp.continuousAt
    have he : dz (pull A φ F) =ᶠ[𝓝 z]
        (pull (dz A) φ F + pull (fun u => A u * dz φ u) φ (dz F)) := by
      filter_upwards [nearby ha,hc,hh.eventually (nearby hf)] with u hu hφ hF
      exact pull_diff hu hφ hF
    have ha' : ContDiffAt ℝ ∞ (dz A) z := smooth_diff ha _
    have hw : ContDiffAt ℝ ∞ (fun u => A u * dz φ u) z := ha.mul (smooth_diff hp _)
    have hf' : ContDiffAt ℝ ∞ (dz F) (φ z) := smooth_diff hf _
    have h₁ : ContDiffAt ℝ ∞ (pull (dz A) φ F) z := ha'.mul (hf.comp z hp)
    have h₂ : ContDiffAt ℝ ∞ (pull (fun u => A u * dz φ u) φ (dz F)) z :=
      hw.mul (hf'.comp z hp)
    have h₃ (j : ℕ) (hj : j < n) : dz^[j] (dz F) (φ z) = 0 :=
      hv (j+1) (Nat.succ_lt_succ hj)
    rw [iterate_succ_apply,(iter_congr he n).eq_of_nhds,iter_add h₁ h₂,
      ih ha' hf (fun j hj => hv j (by omega)),ih hw hf' h₃,hv n (by omega),
      iterate_succ_apply dz n F,pow_succ]
    ring

end Jet

end MockCoefficients
