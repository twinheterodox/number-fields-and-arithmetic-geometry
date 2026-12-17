module

public import MockCoefficients.PrimitiveCoefficients

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Arithmetic

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve
open UpperHalfPlane ModularForm CongruenceSubgroup MatrixGroups LaurentSeries
open scoped Classical ModularForm Modular Manifold
open Arcs
variable {N : ℕ} [NeZero N] {k : ℤ} {f g : ℍ → ℂ}

open Jet Coordinates Filter
variable {M r w d : ℕ} {F G : ℂ → ℂ}

/-- The required direction of the Eichler–Bol theorem for a weak modular
form of integral weight on a principal congruence group. -/
def eichlerCriterion : Prop :=
  ∀ {M r w d : ℕ} [NeZero M] {H : ℂ → ℂ} {a : ℕ → ℂ},
    Weak M ((r+2:ℕ):ℤ) (restrictH H) → FourierAt w d H a →
    (∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧ ∀ n, a n ∈ K) →
    smallIntegral w d a →
    ∃ V, tensorPrimitive r H V ∧ isBoundary (Gamma M) (discrepancy V)

theorem lower_integral (hw : eichlerCriterion)
    (h : Maass M r F G) (c : CuspData w d F G) (hg : restrictH G ≠ 0)
    (ha : ∀ n : ℕ, 0 < n → positivePart w d r F G n ∈ algs) :
    ¬ smallIntegral w d (multiplied w d r F G) := by
  intro hs
  have : NeZero M := ⟨h.level.ne'⟩
  obtain ⟨K,hK,hb,_⟩ := coefficient_number_field h c ha
  have hf : FourierAt w d (bol r F) (multiplied w d r F G) := by
    unfold multiplied
    simpa only [Complex.ofReal_natCast] using c.bol_series h.toWithShadow
  obtain ⟨V,hv,he⟩ := hw (bol_weak h) hf ⟨K,hK,hb⟩ hs
  exact h.nonzero_discrepancy hg hv he

theorem exponential_denominator (hw : eichlerCriterion)
    (h : Maass M r F G) (c : CuspData w d F G) (hg : restrictH G ≠ 0)
    (ha : ∀ n : ℕ, 0 < n → positivePart w d r F G n ∈ algs) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      c * X ≤ Real.log (Denom.least (positivePart w d r F G) X) ∧
      Real.log (Denom.least (positivePart w d r F G) X) ≤ C * X := by
  obtain ⟨δ,hδ,hJ⟩ := large_integral (lower_integral hw h c hg ha)
  apply denominator_transfer h c ha hδ
  exact hJ.mono fun _ hx D hd => hx D (clear_first (by exact_mod_cast c.width) hd)

end Arithmetic
end MockCoefficients
