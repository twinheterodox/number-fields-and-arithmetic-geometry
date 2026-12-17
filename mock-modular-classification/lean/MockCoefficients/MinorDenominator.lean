module

public import MockCoefficients.MinorFamily

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Minors
open Finset Function Matrix Module
open scoped Classical

open Arithmetic Arcs Jet Coordinates Real Filter
variable {M w d q r : ℕ} {F G : ℂ → ℂ}

theorem denominator_from_minors (h : Maass M r F G) (c : CuspData w d F G)
    (ha : ∀ n : ℕ, 0 < n → positivePart w d r F G n ∈ algs)
    {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ) (f : PowerSeries K)
    {C m : ℕ} {α β : ℝ} (hc : 0 < C) (hm : 0 < m) (hq : 0 < q) (hgap : β < α)
    (hs : ∀ᶠ X : ℕ in atTop, Family σ f (multiplied w d r F G) w d q C m X α β) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      c * X ≤ log (Denom.least (positivePart w d r F G) X) ∧
      log (Denom.least (positivePart w d r F G) X) ≤ C * X := by
  obtain ⟨δ,hδ,hJ⟩ := family_lower σ f hc hm hq hgap hs
  apply denominator_transfer h c ha hδ
  exact hJ.mono fun _ hx D hd => hx D (clear_first (by exact_mod_cast c.width) hd)

end Minors
end MockCoefficients
