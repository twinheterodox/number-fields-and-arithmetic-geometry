module

public import MockCoefficients.PatchPrimitive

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

theorem all_tensor_primitives (hf : DifferentiableOn ℂ F upper) (r : ℕ) :
    ∃ V, tensorPrimitive r F V := by
  have h (b : Eichler.Index r) : IsExactOn (fun z => F z * Eichler.weight b z) upper := by
    apply upper_primitive
    apply hf.mul
    unfold Eichler.weight
    apply DifferentiableOn.fun_finsetProd
    intro i _
    generalize b i = j
    fin_cases j <;> simp; fun_prop
  choose V hV using h
  exact ⟨V,hV⟩

theorem tensorPrimitive.sub_const {V : Eichler.Index r → ℂ → ℂ}
    (h : tensorPrimitive r F V) (c : Eichler.Index r → ℂ) :
    tensorPrimitive r F (fun b z => V b z - c b) :=
  fun b z hz => (h b z hz).sub_const _

end Jet
end MockCoefficients
