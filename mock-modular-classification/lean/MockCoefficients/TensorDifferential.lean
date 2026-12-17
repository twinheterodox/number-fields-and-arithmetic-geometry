module

public import MockCoefficients.TensorSection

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
open OAI.NumberTheory.Transcendence.MumfordTate.CForms
open scoped Matrix MatrixGroups
variable {Γ : Subgroup Change}

def tensorPrimitive (r : ℕ) (F : ℂ → ℂ) (V : Eichler.Index r → ℂ → ℂ) : Prop :=
  ∀ b, ∀ z ∈ upper, HasDerivAt (V b) (F z * Eichler.weight b z) z

variable {V : Eichler.Index r → ℂ → ℂ}

theorem tensorPrimitive.read (h : tensorPrimitive r F V) (x : ℂ) (hu : z ∈ upper) :
    HasDerivAt (contraction V x) (F z * (x-z)^r) z := by
  have H := HasDerivAt.fun_sum (u := univ) (fun b (_ : b ∈ univ) =>
    (h b z hu).const_mul (polynomialRead x b))
  simp_rw [mul_left_comm (polynomialRead x _) (F z),← Finset.mul_sum,polynomialRead_weight] at H
  exact H

theorem tensorPrimitive.exact (h : tensorPrimitive r F V) (ht : tensorLaw Γ V) :
    holClass Γ r F = 0 := by
  rw [holClass,LinearMap.coe_mk,AddHom.coe_mk,Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  refine ⟨contraction V,⟨fun u _ => contraction_poly V u,?_,ht.transform⟩,?_⟩
  · exact fun x u hu =>
      ((h.read x hu).differentiableAt.restrictScalars ℝ).differentiableWithinAt
  · intro x u hu v
    rw [((h.read x hu).hasFDerivAt.restrictScalars ℝ).fderiv]
    simp [holDifferential,mul_comm]

end Jet
end MockCoefficients
