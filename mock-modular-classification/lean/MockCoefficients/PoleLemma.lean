module

public import MockCoefficients.Meromorphic

@[expose] public section
noncomputable section
namespace MockCoefficients
open Function


namespace Arcs
open Complex Filter MeasureTheory Set
open UpperHalfPlane hiding I
open scoped Matrix Modular MatrixGroups ModularForm Topology Classical

open scoped Manifold
variable {H : ℂ → ℂ} {k d : ℕ} {Γ : Subgroup Change} [Γ.FiniteIndex]

theorem Invariant.cuspData (h : Invariant Γ k H)
    (hc : Continuous (restrictH H))
    (hm : ∀ g, AtCuspMeromorphic (atCusp k H g))
    (hp : ∃ g, ¬ IsBoundedAtImInfty (atCusp k H g)) :
    Nonempty (CuspData k H) := by
  let T := range (atCusp k H)
  let G (g : Change) : T := ⟨_,mem_range_self g⟩
  let _ : Fintype T := h.orbit.fintype
  have Hm (f : T) : AtCuspMeromorphic f.val := by
    obtain ⟨g,hg⟩ := f.property
    rw [← hg]
    exact hm g
  choose u hu a ha ht using fun f => (Hm f).rate
  refine ⟨⟨hc,h.orbit,u ∘ G,fun g => hu (G g),
    (finite_range u).subset (range_comp_subset_range G u),
    a ∘ G,fun g => ha (G g),fun g => ht (G g),?_⟩⟩
  obtain ⟨g,hg⟩ := hp
  obtain ⟨j,hj⟩ := h.representative g
  refine ⟨j,(hu (G j.val)).lt_of_ne fun e => hg ?_⟩
  have ht' := ht (G j.val)
  rw [← e] at ht'
  have hh : Tendsto (atCusp k H j.val) atImInfty (𝓝 (a (G j.val))) := by
    simpa [G] using ht'
  rw [← hj]
  exact hh.isBigO_one ℝ

/-- A meromorphic expansion at every cusp and a pole at one cusp force
nonvanishing in a progression. Here d clears the principal part at infinity. -/
theorem pole_lemma (h : Invariant Γ k H) (hc : Continuous (restrictH H))
    (hm : ∀ g, AtCuspMeromorphic (atCusp k H g))
    (hp : ∃ g, ¬ IsBoundedAtImInfty (atCusp k H g))
    (ht : Periodic (cleared H d ∘ ofComplex) (↑(1:ℝ) : ℂ))
    (hh : MDiff (cleared H d)) (hb : IsBoundedAtImInfty (cleared H d)) :
    ∃ q r : ℕ, 0 < q ∧ ∀ᶠ n in atTop, n ≡ r [MOD q] → laurent H d n ≠ 0 := by
  obtain ⟨D⟩ := h.cuspData hc hm hp
  exact D.progression (fourier_laurent ht hh hb)

end Arcs

end MockCoefficients
