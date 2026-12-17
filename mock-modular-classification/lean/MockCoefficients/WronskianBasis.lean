module

public import MockCoefficients.WronskianNonzero
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finite

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Wronskian
open Finset Function
open scoped Classical

open Module
variable {E I J : Type} [AddCommGroup E] [Module ℂ E] [Fintype J]

theorem select_basis (a : I → E) (b : J → E) (i : I) (hi : a i ≠ 0)
    (ha : ∀ k, a k ∈ Submodule.span ℂ (Set.range b)) :
    ∃ (n : ℕ) (u : Fin n → I), n ≤ Fintype.card J ∧ i ∈ Set.range u ∧
      LinearIndependent ℂ (a ∘ u) ∧ ∀ k, a k ∈ Submodule.span ℂ (Set.range (a ∘ u)) := by
  have h : LinearIndepOn ℂ a {i} := by rwa [linearIndepOn_singleton_iff]
  let t := h.extend (Set.subset_univ _)
  have ht : LinearIndependent ℂ (fun x : t => a x) :=
    h.linearIndepOn_extend (Set.subset_univ _)
  let S := Submodule.span ℂ (Set.range b)
  have : Module.Finite ℂ S := Module.Finite.span_of_finite ℂ (Set.finite_range b)
  have hc := ht.codRestrict S (fun x => ha x)
  have : Finite t := hc.finite
  let : Fintype t := Fintype.ofFinite t
  let e := (Fintype.equivFin t).symm
  have he : i ∈ t := h.subset_extend (Set.subset_univ _) (Set.mem_singleton i)
  have hdim : finrank ℂ S ≤ Fintype.card J := by
    apply (finrank_span_le_card _).trans
    rw [Set.toFinset_card]
    exact Fintype.card_range_le b
  refine ⟨Fintype.card t,fun j => e j,hc.fintype_card_le_finrank.trans hdim,
    ⟨e.symm ⟨i,he⟩,by simp⟩,ht.comp e e.injective,fun k => ?_⟩
  have heq : Set.range (a ∘ fun j => (e j).val) = a '' t := by
    ext x
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨_,(e j).property,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨e.symm ⟨j,hj⟩,by simp⟩
  rw [heq]
  exact h.image_subset_span_image_extend (Set.subset_univ _) ⟨k,Set.mem_univ k,rfl⟩

end Wronskian
end MockCoefficients
