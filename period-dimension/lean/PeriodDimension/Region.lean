module

public import PeriodDimension.Solid
public import Mathlib.Algebra.MvPolynomial.Eval

@[expose] public section
noncomputable section
namespace PeriodDimension

open MeasureTheory Real MvPolynomial

abbrev Point (n : ℕ) := (Fin n → ℝ) × ℝ

def coord {n : ℕ} (p : Point n) : Option (Fin n) → ℝ
  | none => p.2
  | some i => p.1 i

/-- A finite conjunction of weak polynomial inequalities with integer coefficients. -/
def basicClosed {n : ℕ} (K : Set (Point n)) : Prop :=
  ∃ S : Finset (MvPolynomial (Option (Fin n)) ℤ),
    ∀ p, p ∈ K ↔ ∀ q ∈ S, aeval (coord p) q ≤ (0 : ℝ)

theorem upper (n : ℕ) :
    basicClosed (solid n) ∧ IsCompact (solid n) ∧
      volume (solid n) = ENNReal.ofReal (π^n) := by
  classical
  refine ⟨?_, compact_solid n, exact_volume n⟩
  let lo : Fin n → MvPolynomial (Option (Fin n)) ℤ := fun i => -X (some i)
  let hi : Fin n → MvPolynomial (Option (Fin n)) ℤ := fun i => X (some i) - 1
  let top : MvPolynomial (Option (Fin n)) ℤ :=
    X none * (∏ i : Fin n, (1 + (X (some i))^2)) - 4^n
  refine ⟨Finset.univ.image lo ∪ (Finset.univ.image hi ∪ {-X none, top}), ?_⟩
  rintro ⟨x,z⟩
  rw [polynomial_region]
  simp only [Finset.forall_mem_union, Finset.forall_mem_image]
  simp [lo, hi, top, coord,
    Set.mem_Icc, forall_and, and_assoc]

end PeriodDimension
