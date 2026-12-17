module

public import MockCoefficients.FourierArc

@[expose] public section
noncomputable section
namespace MockCoefficients
open Finset Function


namespace Arcs
open Complex Filter MeasureTheory Set
open scoped Topology

/-- An explicit bound after the Jacobian has been divided out. -/
theorem decay {δ s : ℝ} (hd : 0 < δ) (hs : 0 < s) :
    (s^3)⁻¹ * Real.exp (-(δ / s^2)) ≤ 2 / δ^2 * s := by
  have h := Real.pow_div_factorial_le_exp (δ / s^2) (by positivity) 2
  norm_num at h
  rw [Real.exp_neg]
  have hi := one_div_le_one_div_of_le (by positivity) h
  simp only [one_div] at hi
  refine (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ (s^3)⁻¹)).trans_eq ?_
  field_simp

def minor (f : ℝ → ℂ) (s : ℝ) (D : Set ℝ) := ((s:ℂ)^3)⁻¹ * ∫ x in D, f x

theorem minor_bound {δ s M l : ℝ} {f : ℝ → ℂ} {D : Set ℝ}
    (hd : 0 < δ) (hs : 0 < s) (hm : 0 ≤ M) (hD : D ⊆ Icc l (l+1))
    (h : ∀ x ∈ D, ‖f x‖ ≤ M * Real.exp (-(δ / s^2))) :
    ‖minor f s D‖ ≤ (M * (2 / δ^2)) * s := by
  have h₀ : volume D < ⊤ := lt_of_le_of_lt (measure_mono hD) measure_Icc_lt_top
  have h₁ : volume.real D ≤ 1 := by
    have ht := measureReal_mono (μ := volume) hD measure_Icc_lt_top.ne
    simpa [Real.volume_real_Icc] using ht
  have ht := (norm_setIntegral_le_of_norm_le_const h₀ h).trans
    (mul_le_of_le_one_right (by positivity) h₁)
  rw [minor,norm_mul,norm_inv,norm_pow,norm_real,Real.norm_eq_abs,abs_of_pos hs]
  refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (s^3)⁻¹)).trans ?_
  rw [mul_left_comm, mul_assoc M]
  exact mul_le_mul_of_nonneg_left (decay hd hs) hm

theorem minor_limit {δ M l : ℝ} {s : ℕ → ℝ} {f : ℕ → ℝ → ℂ} {D : ℕ → Set ℝ}
    (hd : 0 < δ) (hm : 0 ≤ M) (hs : Tendsto s atTop (𝓝 0))
    (hp : ∀ᶠ n in atTop, 0 < s n) (hD : ∀ n, D n ⊆ Icc l (l+1))
    (h : ∀ᶠ n in atTop, ∀ x ∈ D n, ‖f n x‖ ≤ M * Real.exp (-(δ / s n ^2))) :
    Tendsto (fun n => minor (f n) (s n) (D n)) atTop (𝓝 0) := by
  apply squeeze_zero_norm' _ (show Tendsto (fun n => M * (2 / δ^2) * s n) atTop (𝓝 0) by
    simpa using hs.const_mul (M * (2 / δ^2)))
  filter_upwards [hp,h] with n hn he
  exact minor_bound hd hn hm (hD n) he

end Arcs

end MockCoefficients
