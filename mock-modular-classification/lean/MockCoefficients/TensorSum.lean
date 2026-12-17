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

abbrev TensorIndex (r : ℕ) := Eichler.Index r
variable {V U W : TensorIndex r → ℂ → ℂ}

def mixedTensor (V W : TensorIndex r → ℂ → ℂ) (c : ℂ) (t : TensorIndex r → ℂ)
    (b : TensorIndex r) (z : ℂ) := V b z - c * conj (W b z) - t b

theorem conj_rep (γ : Change) (a b : TensorIndex r) :
    conj (Eichler.rep γ a b) = Eichler.rep γ a b := by
  simp [Eichler.rep]

theorem mixed_law (h : tensorPrimitive r F V) (k : tensorPrimitive r G W)
    (hf : ∀ γ ∈ Γ, restrictH F ∣[((r+2:ℕ):ℤ)] γ = restrictH F)
    (hg : ∀ γ ∈ Γ, restrictH G ∣[((r+2:ℕ):ℤ)] γ = restrictH G)
    {c : ℂ} (he : isBoundary Γ (fun γ b => discrepancy V γ b - c * conj (discrepancy W γ b))) :
    ∃ t, tensorLaw Γ (mixedTensor V W c t) := by
  obtain ⟨t,ht⟩ := he
  refine ⟨t,?_⟩
  intro γ hγ z b
  have hx := ht γ hγ b
  dsimp only at hx
  rw [← h.discrepancy_eq (hf γ hγ) b z,← k.discrepancy_eq (hg γ hγ) b z] at hx
  simp only [map_sub,map_sum,map_mul,conj_rep] at hx
  simp only [mixedTensor,mul_sub,sum_sub_distrib]
  simp_rw [mul_left_comm (Eichler.rep γ b _) c,← Finset.mul_sum]
  linear_combination hx

theorem read_conj (x : ℂ) (b : TensorIndex r) :
    conj (polynomialRead (conj x) b) = polynomialRead x b := by
  simp [polynomialRead,Eichler.tensor_slope]

theorem contraction_mixed (c : ℂ) (t : TensorIndex r → ℂ) (x : ℂ) :
    contraction (mixedTensor V W c t) x = fun z =>
      contraction V x z - c * conj (contraction W (conj x) z) - ∑ b, polynomialRead x b * t b := by
  funext z
  simp only [contraction,mixedTensor,mul_sub,sum_sub_distrib,map_sum,map_mul,read_conj]
  simp_rw [mul_left_comm (polynomialRead x _) c,← Finset.mul_sum]

end Jet
end MockCoefficients
