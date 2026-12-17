module

public import MockCoefficients.DetectNew
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Eigenforms
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight
open Finset Filter UpperHalfPlane
open scoped Classical ComplexConjugate ModularForm Modular
variable {r M N : ℕ}

open Module Module.End

/-- Existence of a joint eigenvector needs only commutation on the invariant
subspace. The indexing set may be infinite. -/
theorem joint {V ι : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (S : Submodule ℂ V) (hne : S ≠ ⊥) (T : ι → Module.End ℂ V)
    (hs : ∀ i, ∀ x ∈ S, T i x ∈ S)
    (hc : ∀ i j, ∀ x ∈ S, T i (T j x) = T j (T i x)) :
    ∃ x ∈ S, x ≠ 0 ∧ ∀ i, ∃ a : ℂ, T i x = a • x := by
  let A := {U : Submodule ℂ V | U ≤ S ∧ U ≠ ⊥ ∧ ∀ i, ∀ x ∈ U, T i x ∈ U}
  have ha : A.Nonempty := ⟨S,le_rfl,hne,hs⟩
  let dim (U : Submodule ℂ V) := finrank ℂ U
  let U := Function.argminOn dim A ha
  have hu : U ∈ A := Function.argminOn_mem dim A ha
  obtain ⟨x,hx,hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hu.2.1
  refine ⟨x,hu.1 hx,hx',fun i => ?_⟩
  have : Nontrivial U := ⟨⟨⟨x,hx⟩,0,fun h => hx' (congrArg Subtype.val h)⟩⟩
  let R : Module.End ℂ U := (T i).restrict (fun y hy => hu.2.2 i y hy)
  obtain ⟨a,ha'⟩ := R.exists_eigenvalue
  obtain ⟨y,hy⟩ := ha'.exists_hasEigenvector
  let W := U ⊓ eigenspace (T i) a
  have hw : W ∈ A := by
    refine ⟨inf_le_left.trans hu.1,?_,?_⟩
    · have hmem : (y:V) ∈ W := ⟨y.property,mem_eigenspace_iff.mpr
        (congrArg Subtype.val (mem_eigenspace_iff.mp hy.1))⟩
      intro e
      rw [e,Submodule.mem_bot] at hmem
      exact hy.2 (Subtype.ext hmem)
    · intro j z hz
      refine ⟨hu.2.2 j z hz.1,mem_eigenspace_iff.mpr ?_⟩
      rw [hc i j z (hu.1 hz.1),mem_eigenspace_iff.mp hz.2,map_smul]
  have eq : W = U := Submodule.eq_of_le_of_finrank_le inf_le_left
    (le_of_not_gt (Function.not_lt_argminOn dim A hw))
  have h : x ∈ W := eq.symm ▸ hx
  exact ⟨a,mem_eigenspace_iff.mp h.2⟩

end Eigenforms
end MockCoefficients
