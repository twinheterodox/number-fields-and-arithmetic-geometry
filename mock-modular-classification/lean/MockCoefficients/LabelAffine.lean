module

public import MockCoefficients.TwistLabels
public import MockCoefficients.ClassRank
public import MockCoefficients.CMConstant

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Eigenforms
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight
open Finset Filter UpperHalfPlane
open scoped Classical ComplexConjugate ModularForm Modular
variable {r M N : ℕ}

open Arithmetic Jet Arcs Coordinates
variable {m w d : ℕ} {F G : ℂ → ℂ} {K : IntermediateField ℚ ℂ}
variable (P : ∀ s : Weight.Newform r, PrimitivePlane s) [NeZero N]

abbrev ActiveClass (g : CuspSpace N r) :=
  {j : TwistClass r N // ∃ i, tag i = some j ∧ (shadowBasis N r).repr g i ≠ 0}

theorem paired_coordinate (g : CuspSpace N r) (i : Copy r N) :
    (shadowBasis N r).repr g i = (eigenBasis N r).repr g i.bar := by
  rw [shadowBasis,Module.Basis.repr_reindex_apply]
  rfl

theorem active_class_iff (g : CuspSpace N r) (j : TwistClass r N) :
    (∃ i, tag i = some j ∧ (shadowBasis N r).repr g i ≠ 0) ↔
      ∃ i, Twisted i.f (representative j) ∧ (eigenBasis N r).repr g i ≠ 0 := by
  constructor
  · rintro ⟨i,ht,hi⟩
    rw [paired_coordinate] at hi
    exact ⟨i.bar,(tag_some i.bar j).mp ((tag_bar i).trans ht),hi⟩
  · rintro ⟨i,ht,hi⟩
    refine ⟨i.bar,(tag_bar i).trans ((tag_some i j).mpr ht),?_⟩
    rwa [paired_coordinate,i.bar_bar]

theorem all_active_cm (g : CuspSpace N r) :
    (∀ i, (primitiveData P N).inShadow g i → tag i = none) ↔
      ∀ i, (eigenBasis N r).repr g i ≠ 0 → CM i.f := by
  have he (i : Copy r N) : (primitiveData P N).inShadow g i ↔
      (eigenBasis N r).repr g i.bar ≠ 0 := by
    change (shadowBasis N r).repr g i ≠ 0 ↔ _
    rw [paired_coordinate]
  constructor
  · intro h i hi
    apply (tag_none i).mp
    rw [← tag_bar i]
    exact h i.bar ((he i.bar).mpr (by rwa [i.bar_bar]))
  · intro h i hi
    rw [← tag_bar i,tag_none]
    exact h i.bar ((he i).mp hi)

def ratio (P : ∀ s : Weight.Newform r, PrimitivePlane s) (j : TwistClass r N) :=
  (P (representative j)).β

theorem labels_affine (hself : ∀ s : Weight.Newform r, SelfCM s → CM s) :
    (primitiveData P N).Affine tag (ratio P) := by
  have h (i : Copy r N) : ∃ A C : ℂ, A ∈ algs ∧ C ∈ algs ∧ C ≠ 0 ∧
      (P i.f).β = A + C * (tag i).elim 0 (ratio P) := by
    cases ht : tag i with
    | none =>
      exact ⟨_,1,((tag_none i).mp ht).slope (P i.f),one_mem _,one_ne_zero,
        by simp⟩
    | some j =>
      have hw := (tag_some i j).mp ht
      have hn : ¬SelfCM i.f := fun hh => representative_noncm j (hw.cm (hself i.f hh))
      exact hw.affine hn _ _
  choose A C ha hc hn he using h
  exact ⟨A,C,fun i => ⟨ha i,hc i,hn i⟩,he⟩

end Eigenforms
end MockCoefficients
