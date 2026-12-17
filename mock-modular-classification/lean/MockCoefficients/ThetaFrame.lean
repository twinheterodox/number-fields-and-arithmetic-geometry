module

public import MockCoefficients.ThetaCoordinate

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
variable {g : Change} {z : ℍ}

theorem coord_deriv (hg : g ∈ Gamma 4) (hz : thetaSquare z ≠ 0) :
    deriv thetaCoord (g • z : ℍ) * (den g z ^ 2)⁻¹ = deriv thetaCoord z := by
  have hz' : mob g z ∈ upper := by rw [mob_eq]; exact (g • z : ℍ).im_pos
  have hn : thetaSquare (mob g z) ≠ 0 := by
    rw [weight_one_value (theta_level _ hg)]
    exact mul_ne_zero (den_ne g z) hz
  have h : HasDerivAt (mob g) ((den g z ^ 2)⁻¹) z := frac_deriv (det_one g) (den_ne g z)
  have he : (thetaCoord ∘ mob g) =ᶠ[𝓝 (z:ℂ)] thetaCoord := by
    filter_upwards [upper_open.mem_nhds (show (z:ℂ) ∈ upper from z.im_pos)] with x hx
    exact weight_zero_value (coord_invariant _ hg) ⟨x,hx⟩
  rw [← mob_eq]
  exact (((coord_holo hz' hn).hasDerivAt.comp (z:ℂ) h).congr_of_eventuallyEq he.symm).unique
    (coord_holo z.im_pos hz).hasDerivAt

theorem theta_frame (hΓ : Γ ≤ Gamma 4) (hn : thetaSquare z ≠ 0)
    (hu : deriv thetaCoord z ≠ 0) : FrameAt Γ (periods thetaSquare thetaCoord) z := by
  refine ⟨companion thetaSquare thetaCoord z,?_,?_⟩
  · rw [periods_det]
    exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hn)) hu
  intro g hg
  have hb := theta_level _ (hΓ hg)
  apply Prod.ext <;> dsimp only [periods,frame,bottom,companion]
  · rw [← mob_eq,weight_one_value hb]
    unfold den lin
    ring
  · have hne : (den g z ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ (den_ne _ _))
    rw [← mul_div_mul_right _ _ hne,weight_one_deriv hb theta_square_holo,coord_deriv (hΓ hg) hn]
    unfold den lin
    ring

end Monodromy
end MockCoefficients
