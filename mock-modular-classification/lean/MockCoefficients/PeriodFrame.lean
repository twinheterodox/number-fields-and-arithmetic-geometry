module

public import MockCoefficients.FrameDifferential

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

open UpperHalfPlane
variable {B u : ℂ → ℂ}

def periods (B u : ℂ → ℂ) (z : ℍ) : Row := (B z,deriv B z / deriv u z)
def companion (B u : ℂ → ℂ) (z : ℍ) : Row :=
  (z * B z,(B z+z*deriv B z)/deriv u z)

theorem periods_det (B u : ℂ → ℂ) (z : ℍ) :
    (companion B u z).1 * (periods B u z).2 - (companion B u z).2 * (periods B u z).1 =
      -(B z)^2 / deriv u z := by
  dsimp only [companion,periods]
  ring

theorem periods_act {g : Change} (hB : restrictH B ∣[(1:ℤ)] g = restrictH B)
    (hu : restrictH u ∣[(0:ℤ)] g = restrictH u)
    (hd : ∀ z ∈ upper, DifferentiableAt ℂ B z)
    (he : ∀ z ∈ upper, DifferentiableAt ℂ u z) (z : ℍ) :
    periods B u (g • z) = frame (companion B u z) (periods B u z) (bottom g) := by
  apply Prod.ext <;> dsimp only [periods,frame,bottom,companion]
  · rw [← mob_eq,weight_one_value hB]
    unfold den lin
    ring
  · have hne : (den g z ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ (den_ne _ _))
    rw [← mul_div_mul_right _ _ hne,weight_one_deriv hB hd,weight_zero_deriv hu he]
    unfold den lin
    ring

theorem periods_frame (hB : Invariant Γ 1 B) (hu : Invariant Γ 0 u)
    (hd : ∀ z ∈ upper, DifferentiableAt ℂ B z)
    (he : ∀ z ∈ upper, DifferentiableAt ℂ u z) {z : ℍ}
    (hn : B z ≠ 0) (hx : deriv u z ≠ 0) : FrameAt Γ (periods B u) z := by
  refine ⟨companion B u z,?_,fun g hg => periods_act (hB g hg) (hu g hg) hd he z⟩
  rw [periods_det]
  exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hn)) hx

end Monodromy
end MockCoefficients
