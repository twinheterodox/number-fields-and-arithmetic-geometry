module

public import MockCoefficients.TensorLinear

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

variable {V : Eichler.Index r → ℂ → ℂ} {A B : Change → Eichler.Index r → ℂ}

theorem tensorPrimitive.smul (h : tensorPrimitive r F V) (c : ℂ) :
    tensorPrimitive r (c • F) (fun b z => c * V b z) := by
  intro b z hz
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc]
  exact (h b z hz).const_mul c

theorem discrepancy_smul (V : Eichler.Index r → ℂ → ℂ) (c : ℂ) (γ : Change) (b : Eichler.Index r) :
    discrepancy (fun b z => c * V b z) γ b = c * discrepancy V γ b := by
  simp only [discrepancy,difference]
  simp_rw [mul_left_comm (Eichler.rep γ b _) c,← Finset.mul_sum,mul_sub]

theorem isBoundary.add (ha : isBoundary Γ A) (hb : isBoundary Γ B) :
    isBoundary Γ (A+B) := by
  obtain ⟨t,ht⟩ := ha
  obtain ⟨u,hu⟩ := hb
  refine ⟨t+u,fun γ hγ b => ?_⟩
  simp only [Pi.add_apply,mul_add,sum_add_distrib,ht γ hγ,hu γ hγ]
  ring

theorem isBoundary.smul (ha : isBoundary Γ A) (c : ℂ) : isBoundary Γ (c • A) := by
  obtain ⟨t,ht⟩ := ha
  refine ⟨c • t,fun γ hγ b => ?_⟩
  simp only [Pi.smul_apply,smul_eq_mul,ht γ hγ]
  simp_rw [mul_left_comm (Eichler.rep γ b _) c,← Finset.mul_sum,mul_sub]

end Jet
end MockCoefficients
