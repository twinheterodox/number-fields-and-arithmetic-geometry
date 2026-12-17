module

public import MockCoefficients.RowClass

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
variable {V : TensorIndex r → ℂ → ℂ} {F H : ℂ → ℂ}

def frame (a b v : Row) : Row := (v.1*a.1+v.2*b.1,v.1*a.2+v.2*b.2)

theorem frame_onto {a b : Row} (h : a.1*b.2 - a.2*b.1 ≠ 0) : Surjective (frame a b) := by
  intro v
  let d := a.1*b.2 - a.2*b.1
  refine ⟨((v.1*b.2-v.2*b.1)/d,(v.2*a.1-v.1*a.2)/d),?_⟩
  apply Prod.ext <;> dsimp only [frame,d] <;>
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,div_eq_iff h] <;> ring

def FrameAt (Γ : Subgroup Change) (B : ℍ → Row) (z : ℍ) :=
  ∃ a : Row, a.1*(B z).2 - a.2*(B z).1 ≠ 0 ∧
    ∀ g ∈ Γ, B (g • z) = frame a (B z) (bottom g)

def scalarPrimitive (F H : ℂ → ℂ) :=
  ∀ z ∈ upper, HasDerivAt H (F z) z

theorem scalar_offset (hv : tensorPrimitive r F V) (hH : scalarPrimitive F H) :
    ∃ c : ℂ, ∀ z : ℍ, H z = V (fun _ => 1) z + c := by
  let b : TensorIndex r := fun _ => 1
  let D := fun z => H z - V b z
  refine ⟨D UpperHalfPlane.I,fun z => ?_⟩
  rw [add_comm,← sub_eq_iff_eq_add]
  apply Eichler.upper_const D _ z UpperHalfPlane.I
  intro u
  have he := (hH u u.im_pos).sub (hv b u u.im_pos)
  simp [Eichler.weight,b] at he
  exact he

theorem scalar_shift (hv : tensorPrimitive r F V) (hH : scalarPrimitive F H)
    (hf : ∀ g ∈ Γ, restrictH F ∣[((r+2:ℕ):ℤ)] g = restrictH F) (z : ℍ) :
    ∃ a, Regular a ∧ ∀ g ∈ Γ, H (g • z : ℍ) = discrepancy V g (fun _ => 1) + a (bottom g) := by
  obtain ⟨c,hc⟩ := scalar_offset hv hH
  refine ⟨_,(regular_shift (r := r) (fun b => V b z)).add (.scalar c),fun g hg => ?_⟩
  rw [hc,shift_bottom,← add_assoc]
  exact congrArg (· + c) (sub_eq_iff_eq_add.mp (hv.discrepancy_eq (hf g hg) (fun _ => 1) z))

end Monodromy
end MockCoefficients
