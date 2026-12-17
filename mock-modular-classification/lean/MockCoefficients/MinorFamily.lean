module

public import MockCoefficients.MinorMargin
public import MockCoefficients.MinorPrimitive

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Minors
open Finset Function Matrix Module
open scoped Classical

open Arithmetic Jet Real Filter
variable {K : Type} [Field K] [NumberField K]
variable {w d q X r C : ℕ} {a : ℕ → ℂ} {α β : ℝ}

/-- Truncated coefficients of products with a fixed primitive. The auxiliary
factors have a fixed denominator. The approximation error is a multiple
of a power of q after clearing the rows. -/
def Family (σ : K →+* ℂ) (f : PowerSeries K) (a : ℕ → ℂ)
    (w d q C r X : ℕ) (α β : ℝ) :=
  ∃ (T L e k : ℕ) (U : ℝ) (g : Fin T → PowerSeries K) (j : Fin T → ℕ),
    0 < T ∧ T ≤ X+d+1 ∧ 0 < U ∧ log U ≤ β * X ∧
    T * (α * X) ≤ (e:ℝ) * k * log q ∧ L+k ≤ T ∧
    (∀ i, Cleared (X+d) C (g i)) ∧ (∀ i, j i ≤ r) ∧
    LinearIndependent K (table (X+d) (products g f j)).row ∧
    (∀ τ : K →+* ℂ, ∀ i, ∀ n ≤ X+d, ‖τ (PowerSeries.coeff n (products g f j i))‖ ≤ U) ∧
    (∀ n, σ (PowerSeries.coeff n f) = inverseBolCoeff w d 0 (deplete d q a) n) ∧
    ∀ D, Denom.ClearsFull (integralNeg w d a) (integralPos w d a) X D →
      ∃ W : Fin L → PowerSeries K, ∀ i, ∃ R : PowerSeries K, Cleared (X+d) 1 R ∧
        cut (X+d) (((C * D ^ r:ℕ):K) • products g f j i - (q:K)^e • R) ∈
          Submodule.span K (Set.range (cut (X+d) ∘ W))

theorem family_lower (σ : K →+* ℂ) (f : PowerSeries K)
    (hc : 0 < C) (hr : 0 < r) (hq : 0 < q) (hgap : β < α)
    (h : ∀ᶠ X : ℕ in atTop, Family σ f a w d q C r X α β) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ X : ℕ in atTop, ∀ D,
      Denom.ClearsFull (integralNeg w d a) (integralPos w d a) X D → δ * X ≤ log D := by
  obtain ⟨δ,hδ,hm⟩ := margin d C hr hgap
  refine ⟨δ,hδ,?_⟩
  filter_upwards [h,hm] with X hx hm'
  obtain ⟨T,L,e,k,U,g,j,ht,htx,hu,hub,he,hk,hg,hj,hM,hb,hf,happ⟩ := hx
  have : Nonempty (Fin T) := ⟨⟨0,ht⟩⟩
  intro D hD
  obtain ⟨W,hw⟩ := happ D hD
  refine primitive_lower σ hf hD g hg j hj hM W (k := k) ?_ hw hc hr hq hu hb ?_
  · simpa using hk
  · simpa using (hm' T ht htx U hub).trans he

end Minors
end MockCoefficients
