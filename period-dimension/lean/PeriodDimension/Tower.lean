module

public import PeriodDimension.Column

@[expose] public section
noncomputable section
namespace PeriodDimension
open IntermediateField Set Submodule

theorem moves.restrict {S U : Set ℂ} {x : Plane} (h : moves S x)
    (hle : U ⊆ adjoin A S) : moves U x := by
  classical
  intro s hs y hy
  choose t ht hm using fun z : s => exists_finset_of_mem_adjoin (hle (hs z.property))
  obtain ⟨R,hr,hf,hx⟩ := h (Finset.univ.biUnion t) (by
    intro z hz
    obtain ⟨a,_,ha⟩ := Finset.mem_biUnion.mp hz
    exact ht a ha) y hy
  refine ⟨R,hr,?_,hx⟩
  intro a ha
  let b : s := ⟨a,ha⟩
  have sub : adjoin A (t b : Set ℂ) ≤ fixed R := adjoin_le_iff.mpr fun z hz =>
    hf _ (Finset.mem_biUnion.mpr ⟨b,Finset.mem_univ _, hz⟩)
  exact sub (hm b)

theorem finiteOrbits.moves {S : Set ℂ} {x : Plane} {d : ℕ} (h : finiteOrbits d S x)
    (hx : x ≠ 0) : PeriodDimension.moves S x := by
  intro s hs y hy
  obtain ⟨m,p,r,O,hO⟩ := h s hs
  exact O.change hO hx y (fun he => hy 0 (congrFun he 0))

theorem span_in_field {S : Set ℂ} (K : IntermediateField A ℂ) (h : S ⊆ K) :
    (span A S : Set ℂ) ⊆ K :=
  show span A S ≤ K.toSubalgebra.toSubmodule from span_le.mpr h

theorem new_volume {B S : Set ℂ} {z : ℂ} (hz : z ∈ span A B)
    (ht : Transcendental (adjoin A S) z) :
    ∃ b ∈ B, Transcendental (adjoin A S) b := by
  by_contra! h
  let K := adjoin A S
  let C := (algebraicClosure K ℂ).restrictScalars A
  have hh : B ⊆ C := fun _ hb => mem_algebraicClosure_iff.mpr (not_not.mp (h _ hb))
  exact ht (mem_algebraicClosure_iff.mp (span_in_field C hh hz))

theorem many_volumes {B S : Set ℂ}
    (step : ∀ U : Set ℂ, U.Finite → U ⊆ B →
      ∃ z ∈ span A B, Transcendental (adjoin A (S ∪ U)) z) :
    ∃ f : ℕ → ℂ, (∀ i, f i ∈ B) ∧
      AlgebraicIndependent (algebraicClosure (adjoin A S) ℂ) f := by
  have hei : AlgebraicIndepOn (adjoin A S) id (∅ : Set ℂ) :=
    algebraicIndependent_empty_type_iff.mpr (algebraMap (adjoin A S) ℂ).injective
  obtain ⟨U,_,⟨⟨hu,hs⟩,hmax⟩⟩ := exists_maximal_algebraicIndependent ∅ B (empty_subset _) hei
  have hni : U.Infinite := by
    intro hfin
    obtain ⟨z,hz,ht⟩ := step U hfin hs
    obtain ⟨b,hb,htr⟩ := new_volume hz ht
    have htr' : Transcendental (Algebra.adjoin (adjoin A S) (id '' U)) (id b) := by
      rw [Set.image_id, ← IntermediateField.transcendental_adjoin_iff]
      rw [← IntermediateField.adjoin_adjoin_left] at htr
      exact htr
    have hbm : b ∈ U := hmax ⟨hu.insert htr',insert_subset hb hs⟩
      (subset_insert b U) (mem_insert b U)
    exact htr (isAlgebraic_algebraMap (⟨b,subset_adjoin A (S ∪ U) (Or.inr hbm)⟩ :
      adjoin A (S ∪ U)))
  let f := hni.natEmbedding U
  exact ⟨fun i => (f i).val,fun i => hs (f i).property,
    (AlgebraicIndependent.comp hu f f.injective).algebraicClosure⟩

end PeriodDimension
