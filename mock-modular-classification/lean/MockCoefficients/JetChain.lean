module

public import MockCoefficients.PolynomialJet

@[expose] public section
noncomputable section
namespace MockCoefficients
open Finset Function


namespace Jet
open Complex Projection Filter
open scoped ComplexConjugate Topology ContDiff Classical

variable {F G : ℂ → ℂ} {z : ℂ}

theorem nearby (h : ContDiffAt ℝ ∞ F z) :
    ∀ᶠ u in 𝓝 z, DifferentiableAt ℝ F u := by
  have h₁ : ContDiffAt ℝ 1 F z := h.of_le (by simp)
  exact (h₁.eventually (by simp)).mono fun _ hu => hu.differentiableAt one_ne_zero

theorem diff_add (hf : DifferentiableAt ℝ F z) (hg : DifferentiableAt ℝ G z) (e : ℂ) :
    diff e (F+G) z = diff e F z + diff e G z := by
  rw [diff,diff,diff,(hf.hasFDerivAt.add hg.hasFDerivAt).fderiv]
  simp
  ring

theorem iter_add (hf : ContDiffAt ℝ ∞ F z) (hg : ContDiffAt ℝ ∞ G z) (j : ℕ) :
    dz^[j] (F+G) z = dz^[j] F z + dz^[j] G z := by
  induction j generalizing F G with
  | zero => rfl
  | succ j ih =>
    have he : dz (F+G) =ᶠ[𝓝 z] dz F + dz G := by
      filter_upwards [nearby hf,nearby hg] with u hu hv
      exact diff_add hu hv _
    rw [iterate_succ_apply,iterate_succ_apply dz j F,iterate_succ_apply dz j G,
      (iter_congr he j).eq_of_nhds]
    exact ih (smooth_diff hf _) (smooth_diff hg _)

theorem iter_sub (hf : ContDiffAt ℝ ∞ F z) (hg : ContDiffAt ℝ ∞ G z) (j : ℕ) :
    dz^[j] (F-G) z = dz^[j] F z - dz^[j] G z := by
  apply eq_sub_iff_add_eq.mpr
  have hs : ContDiffAt ℝ ∞ (F-G) z := hf.sub hg
  rw [← iter_add hs hg,sub_add_cancel]

theorem chain (hf : DifferentiableAt ℝ F (G z)) (hg : DifferentiableAt ℂ G z) :
    dz (F ∘ G) z = dz F (G z) * dz G z := by
  rw [dz_holo hg]
  have he := hf.hasFDerivAt.comp z (hg.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  change diff (-I) (F ∘ G) z = _
  rw [diff,he.fderiv]
  change (2:ℂ)⁻¹ * (fderiv ℝ F (G z) (1 * deriv G z) +
    -I * fderiv ℝ F (G z) (I * deriv G z)) = _
  rw [one_mul]
  rw [split F (G z) _,split F (G z) _]
  simp only [map_mul,conj_I]
  ring_nf
  simp [I_sq]
  ring

end Jet

end MockCoefficients
