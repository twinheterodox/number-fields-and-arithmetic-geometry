module

public import MockCoefficients.Principal

@[expose] public section
noncomputable section
namespace MockCoefficients
open Function


namespace Arcs
open Complex Filter MeasureTheory Set
open UpperHalfPlane hiding I
open scoped Matrix Modular MatrixGroups ModularForm Topology Classical

open scoped Manifold

variable {w : ℝ} {d : ℕ} {f g : ℍ → ℂ}

theorem clear_add : clear w d (f+g) = clear w d f + clear w d g := by
  ext z
  simp [clear,mul_add]

theorem clear_smul (a : ℂ) : clear w d (a • f) = a • clear w d f := by
  funext z
  simp [clear,mul_left_comm]

theorem clear_zero : clear w d 0 = 0 := by
  funext z
  simp [clear]

theorem Expansion.zero (hw : 0 < w) : Expansion w d 0 := by
  constructor
  · exact hw
  · rw [clear_zero]
    exact fun _ => rfl
  · rw [clear_zero]
    exact mdifferentiable_const
  · rw [clear_zero]
    exact const_boundedAtFilter _ 0

theorem Expansion.add (hf : Expansion w d f) (hg : Expansion w d g) :
    Expansion w d (f+g) := by
  refine ⟨hf.width,?_,?_,?_⟩ <;> rw [clear_add]
  · exact hf.per.add hg.per
  · exact hf.hol.add hg.hol
  · exact BoundedAtFilter.add hf.bdd hg.bdd

theorem Expansion.smul (hf : Expansion w d f) (a : ℂ) :
    Expansion w d (a • f) := by
  refine ⟨hf.width,?_,?_,?_⟩ <;> rw [clear_smul]
  · intro z
    exact congrArg (a • ·) (hf.per z)
  · exact hf.hol.const_smul a
  · exact BoundedAtFilter.smul a hf.bdd

theorem entry_sum {ι : Type} (s : Finset ι) (F : ι → ℍ → ℂ) (c : ι → ℂ)
    (hw : 0 < w) (h : ∀ i, Expansion w d (F i)) (n : ℕ) :
    Expansion w d (∑ i ∈ s, c i • F i) ∧
    entry w d (∑ i ∈ s, c i • F i) n = ∑ i ∈ s, entry w d (F i) n * c i := by
  induction s using Finset.induction_on with
  | empty => simp [Expansion.zero hw,entry,clear_zero,qExpansion_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    refine ⟨((h i).smul _).add ih.1,?_⟩
    rw [← ih.2]
    unfold entry
    rw [clear_add,qExpansion_add ((h i).smul _).analytic ih.1.analytic,clear_smul,
      qExpansion_smul (h i).analytic]
    simp [mul_comm]

end Arcs

end MockCoefficients
