module

public import MockCoefficients.ThetaDeterminant
public import MockCoefficients.ThetaField
public import MockCoefficients.MinorDenominator

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Monodromy
open Polynomial Finset Function
open scoped Classical

open Arcs Jet CongruenceSubgroup
open OAI.NumberTheory.Transcendence.MumfordTate.CForms
open scoped Matrix MatrixGroups Modular ModularForm

variable {M r : ℕ} {Γ : Subgroup Change} {A : Change → TensorIndex r → ℂ}

open Minors Arithmetic Coordinates Real Filter
variable {K ι : Type} [Field K] [NumberField K] [Fintype ι] [Nonempty ι]
variable {w d m s q : ℕ} {ρ : ℂ} {F G : ℂ → ℂ} {σ : K →+* ℂ} {f : PowerSeries K}

theorem theta_denominator (hw : w ≠ 0) (hρ : 0 < ‖ρ‖) (hl : ‖ρ‖ < 1)
    (h : Maass M r F G) (c : CuspData w d F G)
    (ha : ∀ n : ℕ, 0 < n → positivePart w d r F G n ∈ algs)
    (hf : ∀ n, σ (PowerSeries.coeff n f) =
      inverseBolCoeff w d 0 (deplete d q (multiplied w d r F G)) n)
    {a b j : ι → ℕ} (hj : ∀ i, j i ≤ m) (hm : 0 < m) (hq : 0 < q)
    {μ γ α : ℝ} (hgap : μ * log (growthBase ρ w) - log ‖ρ‖ < α)
    (hs : ∀ᶠ X : ℕ in atTop, Estimates hw a b j s d m q X f (multiplied w d r F G) μ γ α) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      c * X ≤ log (Denom.least (positivePart w d r F G) X) ∧
      log (Denom.least (positivePart w d r F G) X) ≤ C * X := by
  obtain ⟨δ,hδ,hJ⟩ := lower_depleted hw hρ hl h c hf hj hm hq hgap hs
  apply denominator_transfer h c ha hδ
  exact hJ.mono fun _ hx D hd => hx D (clear_first (by exact_mod_cast c.width) hd)

end Monodromy
end MockCoefficients
