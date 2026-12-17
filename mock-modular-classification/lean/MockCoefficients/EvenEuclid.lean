module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Monodromy
open Function
open scoped Classical

theorem short_pos (x y : ℤ) (hy : 0 < y) (he : x % 2 ≠ y % 2) :
    ∃ k : ℤ, (x + 2*k*y).natAbs < y.natAbs := by
  let k := -((x+y)/(2*y))
  let r := (x+y) % (2*y)
  have h₀ : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have h₁ : r < 2*y := Int.emod_lt_of_pos _ (by omega)
  have h₂ : x+2*k*y = r - y := by
    have hh := Int.emod_add_mul_ediv (x+y) (2*y)
    rw [show 2*k*y = -(2*y*((x+y)/(2*y))) by unfold k; ring]
    unfold r
    omega
  have h₃ : x+2*k*y ≠ -y := by
    rw [mul_assoc]
    omega
  exact ⟨k,by omega⟩

theorem short (x y : ℤ) (hy : y ≠ 0) (he : x % 2 ≠ y % 2) :
    ∃ k : ℤ, (x + 2*k*y).natAbs < y.natAbs := by
  rcases lt_or_gt_of_ne hy with h|h
  · obtain ⟨k,hk⟩ := short_pos x (-y) (by omega) (by omega)
    refine ⟨-k,?_⟩
    rw [Int.natAbs_neg] at hk
    rwa [show x+2*(-k)*y = x+2*k*(-y) by ring]
  exact short_pos x y h he

end Monodromy
end MockCoefficients
