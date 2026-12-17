module

public import MockCoefficients.PolarCriterion

@[expose] public section
noncomputable section
namespace MockCoefficients
open Function


namespace Coordinates
open Complex Arcs
open UpperHalfPlane hiding I
open scoped Matrix MatrixGroups Modular ModularForm Classical

/-- The support may be indexed by arbitrary labels, including the
indices of a Fourier series after multiplication by a clearing power. -/
theorem over_iff_indexed {ι : Type} {K : IntermediateField ℚ ℂ}
    {F : ℍ → ℂ} {s : Finset ι} {c : ι → ℂ} {r : ι → ℚ}
    (hr : ∀ i ∈ s, 0 < r i) (hinj : Set.InjOn r s)
    (hb : IsBoundedAtImInfty (F - fun z => ∑ i ∈ s, c i * exponential (r i) z)) :
    Over K F ↔ ∀ i ∈ s, c i ∈ K := by
  let a : ℚ → ℂ := fun u => if h : ∃ i ∈ s, r i = u then c h.choose else 0
  have ha (i) (hi : i ∈ s) : a (r i) = c i := by
    have h : ∃ j ∈ s, r j = r i := ⟨i,hi,rfl⟩
    dsimp only [a]
    rw [dite_eq_left h,hinj h.choose_spec.1 hi h.choose_spec.2]
  have he : principalSum (s.image r) a =
      (fun z => ∑ i ∈ s, c i * exponential (r i) z) := by
    funext z
    rw [principalSum, Finset.sum_image hinj]
    exact Finset.sum_congr rfl (fun i hi => by rw [ha i hi])
  rw [← he] at hb
  rw [over_iff_coefficients (s := s.image r) (c := a) ?_ hb]
  · simp only [Finset.forall_mem_image]
    exact forall_congr' fun i => forall_congr' fun hi => by rw [ha i hi]
  · simpa only [Finset.forall_mem_image] using hr

end Coordinates

end MockCoefficients
