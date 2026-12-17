module

public import MockCoefficients.Classes
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

@[expose] public section
noncomputable section
namespace MockCoefficients
open Finset Function

open IntermediateField
open scoped Classical

variable {J : Type} {K : IntermediateField ℚ ℂ} {t : J → ℂ}

theorem outside (h : AlgebraicIndependent K t) (j : J) :
    t j ∉ K ⊔ adjoin ℚ (t '' {j}ᶜ) := by
  rw [← restrictScalars_adjoin_eq_sup]
  intro hm
  have ht : Transcendental (adjoin K (t '' {j}ᶜ)) (t j) :=
    IntermediateField.transcendental_adjoin_iff.mpr
      (h.transcendental_adjoin (s := {j}ᶜ) (i := j) (by simp))
  exact ht (isAlgebraic_algebraMap (⟨t j,hm⟩ : adjoin K (t '' {j}ᶜ)))

theorem exact_degree [Fintype J] (h : AlgebraicIndependent K t) :
    Algebra.trdeg K (adjoin K (Set.range t)) = (Fintype.card J : Cardinal) := by
  let E := adjoin K (Set.range t)
  let u : J → E := fun j => ⟨t j,subset_adjoin K _ (Set.mem_range_self _)⟩
  have hi : AlgebraicIndependent K u := AlgebraicIndependent.of_comp E.val h
  have ht : adjoin K (Set.range u) = ⊤ := by
    apply E.lift_injective
    rw [lift_adjoin, lift_top, ← Set.range_comp]
    rfl
  have hb : IsTranscendenceBasis K u := by
    apply hi.isTranscendenceBasis_iff_isAlgebraic.mpr
    apply IntermediateField.isAlgebraic_adjoin_iff_top.mp
    refine ⟨fun x => ?_⟩
    exact isAlgebraic_algebraMap (⟨x,by rw [ht]; trivial⟩ : adjoin K (Set.range u))
  simpa using hb.cardinalMk_eq_trdeg.symm

end MockCoefficients
