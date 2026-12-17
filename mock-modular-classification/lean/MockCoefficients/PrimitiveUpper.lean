module

public import MockCoefficients.TensorDifferential
public import Mathlib.Analysis.Complex.HasPrimitives

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Jet
open Complex Projection Filter Function
open scoped ComplexConjugate Topology ContDiff Classical

open UpperHalfPlane hiding I
open Arcs Coordinates Finset
open scoped Modular ModularForm

variable {M r q w d : ℕ} {F G : ℂ → ℂ} {z : ℂ}

open Metric

def highDisk (t : ℝ) := ball (t * I : ℂ) t

theorem highDisk_sub (t : ℝ) : highDisk t ⊆ upper := by
  intro z hz
  have h := (abs_im_le_norm (z - t * I)).trans_lt
    (show ‖z - t * I‖ < t from by rwa [← dist_eq_norm])
  simp only [sub_im,mul_I_im,ofReal_re] at h
  change 0 < z.im
  linarith [(abs_lt.mp h).1]

theorem highDisk_mem (t : ℝ) (ht : 0 < t)
    (h : z.re^2 + z.im^2 < 2*t*z.im) : z ∈ highDisk t := by
  rw [highDisk,mem_ball,dist_eq_norm,← sq_lt_sq₀ (norm_nonneg _) ht.le,
    ← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp only [sub_re,sub_im,mul_I_re,mul_I_im,ofReal_re,ofReal_im]
  nlinarith

theorem highDisk_cover (hz : z ∈ upper) : ∃ t : ℝ, z ∈ highDisk t ∧ I ∈ highDisk t := by
  change 0 < z.im at hz
  let x := (z.re^2 + z.im^2) / z.im
  have hx : 0 ≤ x := by unfold x; positivity
  have he : x * z.im = z.re^2 + z.im^2 := div_mul_cancel₀ _ hz.ne'
  have ht : 0 < x + 1 := by positivity
  refine ⟨x+1,highDisk_mem _ ht ?_,highDisk_mem _ ht ?_⟩
  · nlinarith
  · simp only [Complex.I_re,Complex.I_im]; nlinarith

end Jet
end MockCoefficients
