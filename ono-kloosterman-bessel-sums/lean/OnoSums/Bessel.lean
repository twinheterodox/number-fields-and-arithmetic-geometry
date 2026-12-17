module

public import OnoSums.Sums

@[expose] public section
noncomputable section
namespace OnoSums

open Real

variable {x y : ℝ} {ν : ℕ}

theorem power_nn (ν : ℕ) (hx : 0 ≤ x) (i : ℕ) : 0 ≤ power ν x i := by
  unfold power
  positivity

theorem power_sum (ν : ℕ) (hx : 0 ≤ x) : Summable (power ν x) := by
  refine Summable.of_nonneg_of_le (power_nn ν hx) ?_
    ((Real.summable_pow_div_factorial (x^2)).mul_left (x^ν))
  intro i
  unfold power
  rw [pow_add,pow_mul,← mul_div_assoc]
  have h : (1:ℝ) ≤ (i+ν).factorial := by exact_mod_cast Nat.factorial_pos (i+ν)
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (le_mul_of_one_le_right (by positivity) h)

theorem mod_series (ν : ℕ) (x : ℝ) : bessel .modified ν x = ∑' i, power ν x i := by
  simp [bessel]

theorem power_le (ν : ℕ) (hx : 0 ≤ x) (i : ℕ) :
    power ν x i ≤ bessel .modified ν x := by
  rw [mod_series]
  exact (power_sum ν hx).le_tsum i (fun j _ => power_nn ν hx j)

theorem mod_pos (ν : ℕ) (hx : 0 < x) : 0 < bessel .modified ν x := by
  apply lt_of_lt_of_le _ (power_le ν hx.le 0)
  unfold power
  positivity

theorem mod_nn (ν : ℕ) (hx : 0 ≤ x) : 0 ≤ bessel .modified ν x :=
  (power_nn ν hx 0).trans (power_le ν hx 0)

theorem mod_seventh (hx : 0 ≤ x) : x^7 / (6*24) ≤ bessel .modified 1 x := by
  simpa [power,show (3+1).factorial = 24 by decide,show (3:ℕ).factorial = 6 by decide] using
    power_le 1 hx 3

theorem power_div (ν i : ℕ) (x y : ℝ) : power ν (x/y) i = power ν x i / y^(ν+2*i) := by
  simp only [power,div_pow,div_right_comm]

theorem cubic_power (hx : 0 ≤ x) (hy : 1 ≤ y) {i : ℕ} (hi : 3 ≤ ν + 2*i) :
    power ν (x/y) i ≤ power ν x i / y^3 := by
  rw [power_div]
  exact div_le_div_of_nonneg_left (power_nn ν hx i) (by positivity)
    (pow_le_pow_right₀ hy hi)

theorem high_bessel (hx : 0 ≤ x) (hy : 1 ≤ y) (hν : 3 ≤ ν) :
    bessel .modified ν (x/y) ≤ bessel .modified ν x / y^3 := by
  rw [mod_series,mod_series,← tsum_div_const]
  exact (power_sum ν (show 0 ≤ x/y by positivity)).tsum_le_tsum
    (fun i => cubic_power hx hy (by omega)) ((power_sum ν hx).div_const _)

theorem linear_bessel (hx : 0 ≤ x) (hy : 1 ≤ y) :
    bessel .modified 1 (x/y) ≤ x/y + bessel .modified 1 x / y^3 := by
  rw [mod_series,(power_sum 1 (show 0 ≤ x/y by positivity)).tsum_eq_zero_add]
  have h0 : power 1 (x/y) 0 = x/y := by simp [power]
  rw [h0,mod_series,(power_sum 1 hx).tsum_eq_zero_add,add_div]
  apply add_le_add le_rfl
  apply le_trans _ (le_add_of_nonneg_left (div_nonneg (power_nn 1 hx 0) (by positivity)))
  rw [← tsum_div_const]
  exact ((summable_nat_add_iff 1).mpr
    (power_sum 1 (show 0 ≤ x/y by positivity))).tsum_le_tsum
    (fun i => cubic_power hx hy (by omega))
    (((summable_nat_add_iff 1).mpr (power_sum 1 hx)).div_const _)

end OnoSums
