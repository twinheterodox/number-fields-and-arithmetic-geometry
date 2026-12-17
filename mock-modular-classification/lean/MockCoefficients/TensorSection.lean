module

public import MockCoefficients.EichlerTensor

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

def contraction (V : Eichler.Index r → ℂ → ℂ) (x z : ℂ) :=
  ∑ b, polynomialRead x b * V b z

def tensorLaw (Γ : Subgroup Change) (V : Eichler.Index r → ℂ → ℂ) : Prop :=
  ∀ γ ∈ Γ, ∀ z : ℍ, ∀ b, V b (γ • z : ℍ) = ∑ a, Eichler.rep γ b a * V a z

theorem tensorLaw.transform {V : Eichler.Index r → ℂ → ℂ} (h : tensorLaw Γ V)
    (γ : Change) (hg : γ ∈ Γ) (z : ℍ) (x : ℂ) (hx : den γ x ≠ 0) :
    den γ x ^ r * contraction V (mob γ x) (γ • z : ℍ) = contraction V x z := by
  simp only [contraction,h γ hg z,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro a _
  rw [← Finset.sum_mul]
  simp_rw [mul_assoc (den γ x ^ r)]
  rw [← Finset.mul_sum,tensor_mob γ x hx]

open Polynomial

theorem contraction_poly (V : Eichler.Index r → ℂ → ℂ) (z : ℂ) :
    ∃ p : ℂ[X], p.natDegree ≤ r ∧ ∀ x, contraction V x z = p.eval x := by
  refine ⟨∑ b, C ((-1:ℂ)^r) * (-X)^Eichler.ones b * C (V b z),?_,?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro b _
    apply (natDegree_mul_C_le ..).trans
    apply (natDegree_C_mul_le ..).trans
    rw [natDegree_pow,natDegree_neg,natDegree_X,mul_one]
    exact (Fintype.card_subtype_le (fun i => b i = 1)).trans_eq (Fintype.card_fin _)
  · intro x
    simp [contraction,polynomialRead,Eichler.tensor_slope,eval_finsetSum]

end Jet
end MockCoefficients
