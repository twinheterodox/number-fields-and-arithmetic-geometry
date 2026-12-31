module

public import Integrands.Factors
public import Integrands.Volume
public import Integrands.Critical
public import Integrands.Linear

@[expose] public section
noncomputable section
namespace Integrands
open Set IntermediateField
variable {m q : ℕ} {s : Set ℂ} {D : Presentations q}

/-- The direction and its detecting polynomial are chosen on the target alone. -/
theorem one_choice (hq : 2 ≤ q) (hm : 0 < m) (copies' : copies q) (T : System D s m) :
    ∃ z ∈ volumes q, ∀ c, cost D c < m → ∀ u ⊆ D.uses c,
      Transcendental (adjoin A (s ∪ u)) z ∧ Transcendental (FieldOf (s ∪ u)) z := by
  classical
  choose a _ hitA _ small using least T.T
  choose x hx px using fun i => show ∃ y ∈ a i, T.T.proj i y from hitA i
  have rows : ∀ i, ∃ j, T.diff (x i) j ≠ 0 := by
    intro i
    obtain ⟨k,hk⟩ := T.detect i _ (px i)
    by_contra! h
    exact hk (Finset.sum_eq_zero fun j _ => by rw [h j,mul_zero])
  obtain ⟨j,_⟩ := rows ⟨0,hm⟩
  obtain ⟨t,ht,avoid'⟩ := avoid _ rows
  refine ⟨_,copies' _ _ (Nat.zero_le j.val |>.trans_lt j.isLt) T.positive t ht,?_⟩
  intro c hc u hu
  apply many_values
  intro b hb
  obtain ⟨J,P,normal,pr,lift⟩ := T.extend c b (hb.trans (Set.union_subset_union_right _ hu))
  obtain ⟨i,hi⟩ := survives J hq hc
  obtain ⟨f,hf,orbit⟩ := lift _ (small i P normal (pr i hi) (hx i))
  apply (varied t f (T.diff (x i)) (fun l => (hf l).2.1) (fun l => (hf l).2.2)
    (avoid' i)).mono
  rintro _ ⟨w,rfl⟩
  obtain ⟨H,hH,hb',hv⟩ := orbit w
  exact ⟨H,hH,hb',merge t T.v (fun l => f l w) hv⟩

theorem extend_family (hq : 2 ≤ q) (cp : copies q)
    (slice : volumes q ⊆ S q) (fam : ∀ m, 0 < m → Nonempty (System D s m)) :
    ∃ f : ℕ → ℂ, (∀ i, f i ∈ volumes q ∧ f i ∈ S q) ∧ AlgebraicIndependent (FieldOf s) f := by
  classical
  have hei : AlgebraicIndepOn (adjoin A s) id (∅ : Set ℂ) :=
    algebraicIndependent_empty_type_iff.mpr (algebraMap (adjoin A s) ℂ).injective
  obtain ⟨U,_,⟨⟨hu,hs⟩,hmax⟩⟩ := exists_maximal_algebraicIndependent ∅ (volumes q)
    (empty_subset _) hei
  have hni : U.Infinite := by
    intro hfin
    let := hfin.fintype
    choose C hC using fun u : U => D.covers _ (slice (hs u.property))
    let c := Finset.univ.biUnion C
    have sub : U ⊆ D.uses c := fun u h => D.mono
      (show C ⟨u,h⟩ ⊆ c from fun _ h' => Finset.mem_biUnion.mpr
        ⟨⟨u,h⟩,Finset.mem_univ _,h'⟩) (hC ⟨u,h⟩)
    obtain ⟨T⟩ := fam (cost D c + 1) (by omega)
    obtain ⟨b,hb,htr⟩ := one_choice hq (by omega) cp T
    have tr := (htr c (by omega) U sub).1
    have tr' : Transcendental (Algebra.adjoin (adjoin A s) (id '' U)) (id b) := by
      rw [Set.image_id, ← IntermediateField.transcendental_adjoin_iff]
      rw [← IntermediateField.adjoin_adjoin_left] at tr
      exact tr
    have hbm : b ∈ U := hmax ⟨hu.insert tr',insert_subset hb hs⟩
      (subset_insert b U) (mem_insert b U)
    exact tr (isAlgebraic_algebraMap (⟨b,subset_adjoin A (s ∪ U) (Or.inr hbm)⟩ :
      adjoin A (s ∪ U)))
  let f := hni.natEmbedding U
  exact ⟨fun i => (f i).val,fun i => ⟨hs (f i).property,slice (hs (f i).property)⟩,
    (AlgebraicIndependent.comp hu f f.injective).algebraicClosure⟩

end Integrands
