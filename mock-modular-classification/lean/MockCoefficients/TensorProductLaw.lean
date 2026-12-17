module

public import MockCoefficients.BoundarySum
public import MockCoefficients.TensorSum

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
variable {Γ Δ : Subgroup Change} {γ δ : Change}
variable {V W : TensorIndex r → ℂ → ℂ} {A : Change → TensorIndex r → ℂ}

def tensorAction (γ : Change) (t : TensorIndex r → ℂ) (b : TensorIndex r) :=
  ∑ a, Eichler.rep γ b a * t a

theorem rep_mul (γ δ : Change) (b a : TensorIndex r) :
    Eichler.rep (γ*δ) b a = ∑ i : TensorIndex r, Eichler.rep γ b i * Eichler.rep δ i a := by
  have h := Fintype.prod_sum (fun j k => (γ (b j) k : ℂ) * (δ k (a j) : ℂ))
  simpa only [Eichler.rep,Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Int.cast_sum,
    Int.cast_mul,prod_mul_distrib] using h

theorem tensorAction_mul (γ δ : Change) (t : TensorIndex r → ℂ) :
    tensorAction (γ*δ) t = tensorAction γ (tensorAction δ t) := by
  funext b
  simp only [tensorAction,rep_mul,sum_mul,mul_sum,mul_assoc]
  exact sum_comm

theorem tensorAction_add (γ : Change) (x y : TensorIndex r → ℂ) :
    tensorAction γ (x+y) = tensorAction γ x + tensorAction γ y := by
  funext b
  simp only [tensorAction,Pi.add_apply,mul_add,sum_add_distrib]

def tensorCocycle (Γ : Subgroup Change) (A : Change → TensorIndex r → ℂ) :=
  ∀ γ ∈ Γ, ∀ δ ∈ Γ, A (γ * δ) = A γ + tensorAction γ (A δ)

theorem tensorPrimitive.cocycle (h : tensorPrimitive r F V)
    (hf : ∀ γ ∈ Γ, restrictH F ∣[((r+2:ℕ):ℤ)] γ = restrictH F) :
    tensorCocycle Γ (discrepancy V) := by
  intro γ hγ δ hδ
  let U (z : ℍ) (b : TensorIndex r) := V b z
  have he (g : Change) (hg : g ∈ Γ) (z : ℍ) :
      discrepancy V g = U (g • z) - tensorAction g (U z) :=
    funext fun b => (h.discrepancy_eq (hf g hg) b z).symm
  rw [he _ (Γ.mul_mem hγ hδ) UpperHalfPlane.I,he _ hγ (δ • UpperHalfPlane.I),
      he _ hδ UpperHalfPlane.I,mul_smul,tensorAction_mul]
  funext b
  simp only [Pi.add_apply,Pi.sub_apply,tensorAction,mul_sub,sum_sub_distrib]
  ring

end Jet
end MockCoefficients
