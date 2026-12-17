module

public import MockCoefficients.DepletedSeries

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

open Jet Coordinates Projection Filter
variable {M r w d q : ℕ} {F G : ℂ → ℂ}

theorem depleted_obstructions (h : Maass M r F G) (c : CuspData w d F G)
    (hg : restrictH G ≠ 0)
    (ha : ∀ n : ℕ, 0 < n → positivePart w d r F G n ∈ algs) :
    ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧
    ∀ᶠ q : ℕ in atTop,
      let H := bol r (F - project w q 0 F)
      let a := deplete d q (multiplied w d r F G)
      Weak (M*q^2) ((r+2:ℕ):ℤ) (restrictH H) ∧ FourierAt w d H a ∧
      (∀ n, a n ∈ K) ∧ (∀ n, n ≡ d [MOD q] → a n = 0) ∧
      ∃ V, tensorPrimitive r H V ∧ ¬ isBoundary (Gamma (M*q^2)) (discrepancy V) := by
  obtain ⟨K,hK,hb,_⟩ := coefficient_number_field h c ha
  refine ⟨K,hK,?_⟩
  filter_upwards [depleted_obstruction h c hg,eventually_gt_atTop 0] with q hu hq
  have : NeZero (M*q^2) := ⟨(mul_pos h.level (pow_pos hq _)).ne'⟩
  refine ⟨bol_weak (depleted_form h w hq),depleted_series h.toWithShadow c hq,?_,?_,hu⟩
  · intro n
    unfold deplete
    split
    · exact K.zero_mem
    · exact hb n
  · intro n hn
    exact ite_eq_left hn

end Arithmetic
end MockCoefficients
