module

public import MockCoefficients.PolarTail

@[expose] public section
noncomputable section
namespace MockCoefficients
open Function


namespace Coordinates
open Complex Arcs
open UpperHalfPlane hiding I
open scoped Matrix MatrixGroups Modular ModularForm Classical

open Filter

/-- The constant is free. A bounded nonholomorphic correction at the cusp
does not alter any coefficient of the polar part. -/
theorem over_with_remainder {K : IntermediateField ℚ ℂ} {F H : ℍ → ℂ}
    {w : ℚ} {d : ℕ} (h : Expansion w d H)
    (hb : IsBoundedAtImInfty (F - H)) :
    Over K F ↔ ∀ i < d, entry w d H i ∈ K := by
  rw [← over_expansion h]
  have hn := BoundedAtFilter.smul (-1:ℂ) hb
  rw [neg_one_smul,neg_sub] at hn
  exact ⟨fun hF => by simpa using Over.add (Over.bounded hn) hF,
    fun hH => by simpa using Over.add (Over.bounded hb) hH⟩

theorem polar_cusp_iff {K : IntermediateField ℚ ℂ} {H : Change → ℍ → ℂ}
    {F : ℍ → ℂ} {k : ℤ} {w : Change → ℚ} {d : Change → ℕ}
    (he : ∀ g, Expansion (w g) (d g) (H g))
    (hb : ∀ g : Change, IsBoundedAtImInfty ((F ∣[k] g) - H g)) :
    Polar K k F ↔ ∀ g i, i < d g → entry (w g) (d g) (H g) i ∈ K :=
  forall_congr' fun g => over_with_remainder (he g) (hb g)

end Coordinates

namespace Arcs
open Complex Filter MeasureTheory Set
open UpperHalfPlane hiding I
open scoped Matrix Modular MatrixGroups ModularForm Topology Classical

open scoped Manifold

namespace Family
open Coordinates
variable {ι : Type} [Fintype ι] {Γ : Subgroup Change} {k : ℕ}
  (V : Family ι Γ k) {K : IntermediateField ℚ ℂ}

theorem polar_local_iff (hw : ∀ g, ∃ w : ℚ, V.width g = (w:ℝ)) (c : ι → ℂ) :
    Polar K k (restrictH (V.total c)) ↔ ∀ g l, l < V.depth g → V.localCoeff c g l ∈ K := by
  have aux (g : Change) : Over K (atCusp k (V.total c) g) ↔
      ∀ l < V.depth g, V.localCoeff c g l ∈ K := by
    obtain ⟨w,hw⟩ := hw g
    have hh := (V.localEntry c g 0).1
    unfold localCoeff
    rw [hw] at hh ⊢
    exact over_expansion hh
  constructor
  · exact fun h g => (aux g).mp (h g⁻¹)
  intro h g
  simpa only [atCusp,inv_inv] using (aux g⁻¹).mpr (h g⁻¹)

end Family
end Arcs

end MockCoefficients
