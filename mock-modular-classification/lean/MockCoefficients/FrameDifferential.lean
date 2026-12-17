module

public import MockCoefficients.RowFrame

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Monodromy
open Polynomial Finset Function
open scoped Classical

open Arcs Jet CongruenceSubgroup
open OAI.NumberTheory.Transcendence.MumfordTate.CForms
open scoped Matrix MatrixGroups Modular ModularForm

variable {M r : ℕ} {Γ : Subgroup Change} {A : Change → TensorIndex r → ℂ}

open UpperHalfPlane Filter
open scoped Topology
variable {B u : ℂ → ℂ} {g : Change}

theorem weight_one_value (hB : restrictH B ∣[(1:ℤ)] g = restrictH B) (z : ℍ) :
    B (mob g z) = den g z * B z := by
  have he := congrFun hB z
  rw [ModularForm.SL_slash_apply,zpow_neg,zpow_one,← div_eq_mul_inv] at he
  rw [mob_eq,den_eq,mul_comm]
  exact (div_eq_iff (denom_ne_zero g z)).mp he

theorem weight_zero_value (hu : restrictH u ∣[(0:ℤ)] g = restrictH u) (z : ℍ) :
    u (mob g z) = u z := by
  have he := congrFun hu z
  rw [ModularForm.SL_slash_apply,neg_zero,zpow_zero,mul_one] at he
  rw [mob_eq]
  exact he

theorem weight_one_deriv (hB : restrictH B ∣[(1:ℤ)] g = restrictH B)
    (hd : ∀ z ∈ upper, DifferentiableAt ℂ B z) (z : ℍ) :
    deriv B (g • z : ℍ) * (den g z ^ 2)⁻¹ =
      (g 1 0 : ℂ) * B z + den g z * deriv B z := by
  have hz : mob g z ∈ upper := by rw [mob_eq]; exact (g • z : ℍ).im_pos
  have h : HasDerivAt (mob g) ((den g z ^ 2)⁻¹) z := frac_deriv (det_one g) (den_ne g z)
  have he : (B ∘ mob g) =ᶠ[𝓝 (z:ℂ)] fun x => den g x * B x := by
    filter_upwards [upper_open.mem_nhds (show (z:ℂ) ∈ upper from z.im_pos)] with x hx
    exact weight_one_value hB ⟨x,hx⟩
  have hD : HasDerivAt (den g) (g 1 0 : ℂ) z := lin_deriv _ _ _
  rw [← mob_eq]
  exact (((hd _ hz).hasDerivAt.comp (z:ℂ) h).congr_of_eventuallyEq he.symm).unique
    (hD.mul (hd _ z.im_pos).hasDerivAt)

theorem weight_zero_deriv (hu : restrictH u ∣[(0:ℤ)] g = restrictH u)
    (hd : ∀ z ∈ upper, DifferentiableAt ℂ u z) (z : ℍ) :
    deriv u (g • z : ℍ) * (den g z ^ 2)⁻¹ = deriv u z := by
  have hz : mob g z ∈ upper := by rw [mob_eq]; exact (g • z : ℍ).im_pos
  have h : HasDerivAt (mob g) ((den g z ^ 2)⁻¹) z := frac_deriv (det_one g) (den_ne g z)
  have he : (u ∘ mob g) =ᶠ[𝓝 (z:ℂ)] u := by
    filter_upwards [upper_open.mem_nhds (show (z:ℂ) ∈ upper from z.im_pos)] with x hx
    exact weight_zero_value hu ⟨x,hx⟩
  rw [← mob_eq]
  exact (((hd _ hz).hasDerivAt.comp (z:ℂ) h).congr_of_eventuallyEq he.symm).unique
    (hd _ z.im_pos).hasDerivAt

end Monodromy
end MockCoefficients
