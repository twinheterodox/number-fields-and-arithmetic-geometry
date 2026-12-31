module

public import Multiplicity.Law

@[expose] public section
noncomputable section
namespace Multiplicity
open Finset

variable {k : ℕ}

theorem Row.scale (r : Row) : r.raw k = 432 * r.weight k := by
  have h : (r.chambers : ℝ) * r.stab = 432 := by exact_mod_cast r.transporters
  have hp : (0 : ℝ) < r.stab := by exact_mod_cast r.pos
  unfold raw weight
  field_simp
  linear_combination (r.mult : ℝ) * h

theorem Row.nonneg (r : Row) : 0 ≤ r.weight k := by unfold weight; positivity

theorem Residual.cancel (r : Residual) : r.mean = 0 := by
  apply sum_eq_zero
  intro i _
  have hc (t : Fin 3) (ht : t ≠ 0) :
      (∑ j : Fin 3, (r.rePart i * cosine (j*t) + r.other i * cosine (j*t+1))) = 0 := by
    fin_cases t
    · exact (ht rfl).elim
    all_goals
      simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty, cosine]
      norm_num; ring
  rw [hc _ (r.noncentral _), zero_div]

variable {m : Labels k → ℕ}

theorem Ordinary.nonneg (o : Ordinary m) (b) : 0 ≤ o.mass b :=
  mul_nonneg (by norm_num) (sum_nonneg fun _ _ => Row.nonneg _)

theorem Ordinary.expand (o : Ordinary m) (x) :
    6 * ((m 0 : ℝ) - m x) = ∑ b, if pairing x b ≠ 0 then o.mass b else 0 := by
  have e := congrArg₂ (· - ·) (o.transfer 0) (o.transfer x)
  rw [add_sub_add_left_eq_sub, ← sum_sub_distrib] at e
  apply mul_left_cancel₀ (show (144 : ℝ) ≠ 0 by norm_num)
  rw [mul_sum]
  refine Eq.trans (b := 2 * 432 * (m 0 : ℝ) - 2 * 432 * m x) (by ring) (e.trans ?_)
  apply sum_congr rfl
  intro b _
  have hz : pairing 0 b = 0 := by simp [pairing, dot]
  simp_rw [hz, Residual.cancel, Row.scale, ← mul_sum, mass]
  by_cases h : pairing x b = 0 <;> simp [cosine, h]
  ring

theorem Ordinary.reduce (o : Ordinary m)
    (off : ∀ b, (∀ a, b ≠ diagonal a) → o.mass b = 0) (x) :
    6 * ((m 0 : ℝ) - m x) = ∑ a ∈ visible (total x), o.mass (diagonal a) := by
  rw [o.expand, sum_diagonal _ (fun b hb => by simp [off b hb])]
  simp_rw [on_diagonal, visible, sum_filter]

end Multiplicity
