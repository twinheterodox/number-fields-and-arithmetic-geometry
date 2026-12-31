module

public import Multiplicity.Matching

@[expose] public section
noncomputable section
namespace Multiplicity
open Finset
variable {n : ℕ} {u : Tower n}

theorem over_fixed (hn : n = 133 ∨ n = 247) (s : Steps u) {j} (hj : j ∣ n) (r) :
    ((u.space (Nat.gcd j r)).dim : ℝ) ≤ (u.space j).trace r := by
  by_cases hr : j ∣ r
  · rw [Nat.gcd_eq_left hr, Action.identity _ hr]
  · exact (s j hj r hr).compare hn (Nat.gcd_dvd_left _ _) hj

theorem monotone_dim (hn : n = 133 ∨ n = 247) (s : Steps u) {i j}
    (hi : i ∣ j) (hj : j ∣ n) : (u.space i).dim ≤ (u.space j).dim := by
  have h := (over_fixed hn s hj i).trans ((u.space j).bound i)
  rw [Nat.gcd_comm, Nat.gcd_eq_left hi] at h
  exact_mod_cast h

theorem invariants (hn : n = 133 ∨ n = 247) (s : Steps u) {i j}
    (hi : i ∣ j) (hj : j ∣ n) : (u.space i).dim ≤ (u.space j).fixed i := by
  have lower (r : ℕ) : ((u.space i).dim : ℝ) ≤ (u.space j).trace (i*r) := by
    refine le_trans ?_ (over_fixed hn s hj _)
    exact_mod_cast monotone_dim hn s (Nat.dvd_gcd hi (dvd_mul_right i r))
      ((Nat.gcd_dvd_left _ _).trans hj)
  have h := sum_le_sum (s := range (j/i)) (fun r _ => lower r)
  rw [Action.project _ hi, sum_const, card_range, nsmul_eq_mul] at h
  have hp : 0 < j := Nat.pos_of_dvd_of_pos hj (by omega)
  have hc : (0 : ℝ) < (j/i : ℕ) := by
    have : 0 < j/i := Nat.div_pos (Nat.le_of_dvd hp hi) (Nat.pos_of_dvd_of_pos hi hp)
    exact_mod_cast this
  exact_mod_cast le_of_mul_le_mul_left h hc

end Multiplicity
