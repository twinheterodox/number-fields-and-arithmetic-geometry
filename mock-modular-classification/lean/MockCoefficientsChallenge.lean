module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

@[expose] public section
noncomputable section
namespace MockCoefficients
open IntermediateField Finset
open scoped Classical

def generated {ι : Type} (K : IntermediateField ℚ ℂ) (x : ι → ℂ) :=
  K ⊔ IntermediateField.adjoin ℚ (Set.range x)

/-- A left inverse supported on a finite list of positive coefficient rows.
Index n represents the coefficient at n+1. -/
def separates {ι : Type} (E : IntermediateField ℚ ℂ) (B : ℕ → ι → ℂ) :=
  ∃ (S : Finset ℕ) (W : ι → ℕ → ℂ), (∀ i n, W i n ∈ E) ∧
    ∀ i j, (∑ n ∈ S, W i n * B n j) = if i=j then 1 else 0

def expansion {ι : Type} [Fintype ι] (E : IntermediateField ℚ ℂ)
    (a b w : ℕ → ℂ) (B : ℕ → ι → ℂ) (t : ι → ℂ) :=
  (∀ n, b n ∈ E) ∧ (∀ n, w n ∈ E) ∧ (∀ n, w n ≠ 0) ∧
  (∀ n j, B n j ∈ E) ∧ ∀ n, w n * a n = b n + ∑ j, B n j * t j

theorem extraction {ι : Type} [Fintype ι] (S : Finset ℕ) (W : ι → ℕ → ℂ)
    (B : ℕ → ι → ℂ) (h : ∀ i j, (∑ n ∈ S, W i n * B n j) = if i=j then 1 else 0)
    (t : ι → ℂ) (i : ι) :
    (∑ n ∈ S, W i n * (∑ j, B n j*t j)) = t i := by
  sorry

theorem coefficient_field {ι : Type} [Fintype ι] {K E : IntermediateField ℚ ℂ}
    {a b w : ℕ → ℂ} {B : ℕ → ι → ℂ} {t : ι → ℂ}
    (base : K ≤ E) (polar : E ≤ generated K a) (rank : separates E B)
    (h : expansion E a b w B t) :
    generated K a = generated E t := by
  sorry

theorem classify {ι : Type} [Fintype ι] {K E : IntermediateField ℚ ℂ}
    {a b w : ℕ → ℂ} {B : ℕ → ι → ℂ} {t : ι → ℂ}
    (base : K ≤ E) (polar : E ≤ generated K a) (rank : separates E B)
    (h : expansion E a b w B t) (trans : ∀ i, t i ∉ K) :
    (∀ n, a n ∈ K) ↔ E = K ∧ IsEmpty ι := by
  sorry

theorem coefficient_test {ι : Type} [Fintype ι] {K : IntermediateField ℚ ℂ}
    {a b w : ℕ → ℂ} {B : ℕ → ι → ℂ} {t : ι → ℂ}
    (h : expansion K a b w B t)
    (ind : ∀ i, t i ∉ K ⊔ IntermediateField.adjoin ℚ (t '' {i}ᶜ))
    (n : ℕ) : a n ∈ K ↔ ∀ i, B n i = 0 := by
  sorry

end MockCoefficients
