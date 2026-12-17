module

public import MockCoefficients.TensorObstruction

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

variable {V U W : Eichler.Index r → ℂ → ℂ}

theorem tensorPrimitive.plus (h : tensorPrimitive r F V) (k : tensorPrimitive r G U) (c : ℂ) :
    tensorPrimitive r (F + c • G) (fun b z => V b z + c * U b z) := by
  intro b z hz
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc]
  exact (h b z hz).add ((k b z hz).const_mul c)

theorem discrepancy_plus (V U : Eichler.Index r → ℂ → ℂ) (c : ℂ) (γ : Change) (b : Eichler.Index r) :
    discrepancy (fun b z => V b z + c * U b z) γ b =
      discrepancy V γ b + c * discrepancy U γ b := by
  simp only [discrepancy,difference,mul_add,sum_add_distrib]
  simp_rw [mul_left_comm (Eichler.rep γ b _) c,← Finset.mul_sum]
  ring

end Jet
end MockCoefficients
