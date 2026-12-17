module

public import MockCoefficients.ThetaMass

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Minors
open Finset Function Matrix Module
open scoped Classical

open Monodromy Real Filter
variable {w q : ℕ} {A : ℝ}

theorem cheap_radius (hw : w ≠ 0) (hA : 2 ≤ A) :
    ∃ ρ : ℂ, 0 < ‖ρ‖ ∧ ‖ρ‖ < 1 ∧
      A⁻¹ * log (growthBase ρ w) - log ‖ρ‖ ≤ (4 * log (2*A) + 2) / A := by
  have hp : 0 < A := by linarith
  have hi : 0 < A⁻¹ := inv_pos.mpr hp
  have hh : A⁻¹ ≤ 2⁻¹ := by simpa using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) hA
  let ρ : ℂ := ((1 - A⁻¹ : ℝ) : ℂ)
  have he : ‖ρ‖ = 1 - A⁻¹ := by
    rw [show ρ = ((1-A⁻¹ : ℝ) : ℂ) from rfl,Complex.norm_real,Real.norm_of_nonneg (by linarith)]
  have hr : 0 < ‖ρ‖ := by linarith
  have hl : ‖ρ‖ < 1 := by linarith
  refine ⟨ρ,hr,hl,?_⟩
  have hc : A⁻¹ ≤ 1-‖ρ^w‖ := by
    rw [norm_pow]
    have hu := pow_le_pow_of_le_one hr.le hl.le (Nat.one_le_iff_ne_zero.mpr hw)
    rw [pow_one] at hu
    linarith
  have hv : 0 < 1-‖ρ^w‖ := hi.trans_le hc
  have hz : (1-‖ρ^w‖)⁻¹ ≤ A := by
    simpa using (one_div_le_one_div_of_le hi hc)
  have hu := log_le_log (by positivity : 0 < 2*(1-‖ρ^w‖)⁻¹)
    (mul_le_mul_of_nonneg_left hz (by norm_num : (0:ℝ) ≤ 2))
  have ht : -log ‖ρ‖ ≤ 2 * A⁻¹ := by
    rw [← log_inv]
    apply (log_le_sub_one_of_pos (inv_pos.mpr hr)).trans
    rw [sub_le_iff_le_add,inv_le_iff_one_le_mul₀ hr]
    rw [he]
    nlinarith [mul_le_mul_of_nonneg_left hh hi.le]
  unfold growthBase
  rw [log_pow,div_eq_mul_inv]
  norm_num
  rw [norm_pow] at hu
  nlinarith [mul_le_mul_of_nonneg_left hu hi.le]

theorem gap_radius (hw : w ≠ 0) (hA : 2 ≤ A) {b : ℕ}
    (hb : 2*(4*log (2*A)+2) < (b:ℝ)*log q) :
    ∃ ρ : ℂ, 0 < ‖ρ‖ ∧ ‖ρ‖ < 1 ∧
      A⁻¹ * log (growthBase ρ w) - log ‖ρ‖ < (b:ℝ)*log q / (2*A) := by
  obtain ⟨ρ,hr,hl,he⟩ := cheap_radius hw hA
  have hp : 0 < A := by linarith
  refine ⟨ρ,hr,hl,he.trans_lt ?_⟩
  rw [div_mul_eq_div_div]
  exact (div_lt_div_iff_of_pos_right hp).mpr ((lt_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    (by linarith))

end Minors
end MockCoefficients
