module
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Tactic.FunProp

@[expose] public section
noncomputable section
namespace PeriodDimension
open MeasureTheory Set Real

def f (x : ℝ) := 4/(1+x^2)
def cube (n : ℕ) : Set (Fin n → ℝ) := univ.pi (fun _ => Icc 0 1)
def height {n : ℕ} (x : Fin n → ℝ) := ∏ i, f (x i)
def solid (n : ℕ) : Set ((Fin n → ℝ) × ℝ) :=
  {p | p.1 ∈ cube n ∧ p.2 ∈ Icc 0 (height p.1)}

theorem unit_integral : (∫ x in Icc (0:ℝ) 1, f x) = π := by
  sorry

theorem product_integral (n : ℕ) :
    (∫ x in cube n, height x) = π^n := by
  sorry

theorem polynomial_region {n : ℕ} (x : Fin n → ℝ) (z : ℝ) :
    (x,z) ∈ solid n ↔ (∀ i, x i ∈ Icc (0:ℝ) 1) ∧ 0 ≤ z ∧
      z * (∏ i, (1 + (x i)^2)) ≤ 4^n := by
  sorry

theorem compact_solid (n : ℕ) : IsCompact (solid n) := by
  sorry

theorem exact_volume (n : ℕ) : volume (solid n) = ENNReal.ofReal (π^n) := by
  sorry

theorem weight_obstruction {K : Type} [Field K] (n d : ℕ) (p : Polynomial K)
    (hd : p.natDegree ≤ d) (h : Set.Infinite {x : K | p.eval x = x^n}) :
    n ≤ d := by
  sorry

theorem least_dimension {K : Type} [Field K] (n : ℕ) (V : ℕ → ℝ → Prop)
    (realize : ∀ t : ℝ, 0 ≤ t → volume (solid n) = ENNReal.ofReal t → V (n+1) t)
    (orbit : ∀ d : ℕ, V (d+1) (π^n) → ∃ p : Polynomial K,
      p.natDegree ≤ d ∧ Set.Infinite {x : K | p.eval x = x^n}) :
    IsLeast {m : ℕ | 0 < m ∧ V m (π^n)} (n+1) := by
  sorry

end PeriodDimension
