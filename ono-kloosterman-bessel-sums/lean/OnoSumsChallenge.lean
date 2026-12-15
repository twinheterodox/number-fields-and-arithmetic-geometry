module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace OnoSums
open Finset Real

def majorant (j : ℕ) : ℝ := 1 / ((j:ℝ)+2)^3

theorem separation (P : IntermediateField ℚ ℂ) (b a delta S : ℂ)
    (hb : b ∈ P) (hn : b ≠ 0) (ha : a ∈ P) (hd : delta ∈ P)
    (hp : Transcendental P (π:ℂ)) (eq : a = delta + π*b*S) (hs : S ≠ 0) :
    Transcendental P S := by
  sorry

theorem cubic_partial (n : ℕ) :
    (∑ j ∈ range (n+1), majorant j) + 1/(2*((n:ℝ)+2)^2) ≤ 1/4 := by
  sorry

theorem cubic_tail : Summable majorant ∧ (∑' j, majorant j) ≤ 1/4 := by
  sorry

theorem tail_bound (a : ℕ → ℝ) (s : ℕ → ℕ) (u : ℕ → ℝ)
    (ha : ∀ m, 0 ≤ a m) (hs : ∀ m, 3 ≤ s m) (hu : ∀ j, |u j| ≤ 1)
    (h : Summable a) :
    let T := fun j : ℕ => |u j| * ∑' m, a m / ((j:ℝ)+2)^(s m)
    Summable T ∧ (∑' j, T j) ≤ (∑' m, a m)/4 := by
  sorry

theorem seventh_term {x g : ℝ} (hg : 1 ≤ g) (hx : 6*g < x/2) :
    4*(81*(x/2)*√g) < (x/2)^7 / (6*24) := by
  sorry

theorem weight_two {x g leading linear rest : ℝ} (hg : 1 ≤ g) (hx : 6*g < x/2)
    (hlead : (x/2)^7 / (6*24) ≤ leading)
    (hl : |linear| ≤ 81*(x/2)*√g) (hr : |rest| ≤ leading/4) :
    0 < leading + linear + rest := by
  sorry

end OnoSums
