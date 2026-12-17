module

public import MockCoefficients.WronskianSlow

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Wronskian
open Finset Function
open scoped Classical

open Arcs Jet Monodromy Minors UpperHalfPlane
open scoped Matrix MatrixGroups Modular ModularForm
variable {f : ℂ → ℂ} {g : Change}

theorem shift_analytic (hf : AnalyticOnNhd ℂ f upper) (g : Change) :
    AnalyticOnNhd ℂ (f ∘ mob g) upper := by
  intro z hz
  let u : ℍ := ⟨z,hz⟩
  have hu : mob g u ∈ upper := by rw [mob_eq]; exact (g • u : ℍ).im_pos
  exact (hf _ hu).comp (analytic_mob g u)

theorem shifted_deriv (hd : ∀ u ∈ upper, DifferentiableAt ℂ f u) (g : Change) (z : ℍ) :
    deriv (f ∘ mob g) z = deriv f (g • z : ℍ) * (den g z ^ 2)⁻¹ := by
  have hz : mob g z ∈ upper := by rw [mob_eq]; exact (g • z : ℍ).im_pos
  have h : HasDerivAt (mob g) ((den g z ^ 2)⁻¹) z := frac_deriv (det_one g) (den_ne g z)
  rw [← mob_eq]
  exact ((hd _ hz).hasDerivAt.comp (z:ℂ) h).deriv

theorem moved_deriv (hd : ∀ u ∈ upper, DifferentiableAt ℂ f u)
    (hs : Slow (fun z => f (g • z : ℍ))) :
    Slow (fun z => deriv f (g • z : ℍ)) := by
  have he : Slow (restrictH (f ∘ mob g)) := by
    have h : restrictH (f ∘ mob g) = fun z => f (g • z : ℍ) := by
      funext z
      simp only [restrictH,Function.comp_apply,mob_eq]
    rwa [h]
  have ht := (he.deriv (shift_analytic (holo_analytic hd) g)).mul ((slow_den g).pow 2)
  simpa only [restrictH,shifted_deriv hd,mul_assoc,inv_mul_cancel₀
    (pow_ne_zero 2 (den_ne g _)),mul_one] using ht

end Wronskian
end MockCoefficients
