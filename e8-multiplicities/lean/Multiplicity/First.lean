module

public import Multiplicity.Vertex
public import Multiplicity.Tower

@[expose] public section
noncomputable section
namespace Multiplicity
open Finset

variable {k n : ℕ} {m : Labels k → ℕ} {u : Tower n}

theorem First.lower (a : First m u) {s} (h : law m s) : s ≤ (u.space 1).dim := by
  have he := a.comparison.matching
  rw [Nat.cast_one, div_one] at he
  simp_rw [all_vertices _ _ a.primitive, mul_ite, mul_one, mul_zero] at he
  rw [sum_ite_eq', ite_eq_left (mem_univ _), a.transport, a.other.zero, law_mass h] at he
  have hp : (0 : ℝ) < a.order := by exact_mod_cast a.positive
  have ht : (∑ t, a.torus t) / a.order ≤ 1 := by
    apply (div_le_iff₀ hp).mpr
    simpa using sum_le_card_nsmul univ a.torus 1 (fun t _ => a.bounded t)
  have hb := a.action.bound 1
  rw [a.multiplicity] at hb
  have hm : ((9 ^ k * (1 + 9 * s) : ℕ) : ℝ) / 9^(k+1) = (s : ℝ) + 1/9 := by
    push_cast
    rw [pow_succ]
    field_simp
    ring
  rw [add_div, hm] at he
  have hx : (0 : ℝ) ≤ (∑ l, ∑ x, a.companion l x : ℕ) / (9:ℝ)^(k+1) := by positivity
  have : (s : ℝ) ≤ (u.space 1).dim := by linarith
  exact_mod_cast this

end Multiplicity
