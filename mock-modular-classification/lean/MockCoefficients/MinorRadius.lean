module

public import MockCoefficients.MinorMass
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Minors
open Finset Function Matrix Module
open scoped Classical

open PowerSeries Real Filter
variable {K : Type} [Field K] {σ : K →+* ℂ} {ρ : ℂ} {f g u : PowerSeries K} {U V : ℝ}

theorem Mass.coeff_bound (hf : Mass σ ρ f U) (hr : 0 < ‖ρ‖) (hρ : ‖ρ‖ ≤ 1)
    {n X : ℕ} (hn : n ≤ X) : ‖σ (coeff n f)‖ ≤ U / ‖ρ‖ ^ X := by
  apply (le_div_iff₀ (pow_pos hr _)).mpr
  exact (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (norm_nonneg _) hρ hn) (norm_nonneg _)).trans (hf.coefficient n)

theorem weighted_product (hf : Mass σ ρ f U) (hg : Mass σ ρ g U) (hu : Mass σ ρ u V)
    {j H : ℕ} (hj : j ≤ H) : Mass σ ρ (f^j * g^(H-j) * u) (U^H * V) := by
  have hh := ((hf.pow j).mul (hg.pow (H-j))).mul hu
  rwa [← pow_add,Nat.add_sub_of_le hj] at hh

theorem radius_slope {α β γ : ℝ} (hρ : 0 < ‖ρ‖) (hU : 1 ≤ U) (hV : 0 < V) (d : ℕ)
    (he : α * log U - log ‖ρ‖ < β) :
    ∀ᶠ X : ℕ in atTop, ∀ H : ℕ, (H:ℝ) ≤ α * X + γ →
      log (U^H * V / ‖ρ‖^(X+d)) ≤ β * X := by
  let a := β - (α * log U - log ‖ρ‖)
  let b := γ * log U + log V - d * log ‖ρ‖
  have ha : 0 < a := sub_pos.mpr he
  filter_upwards [eventually_ge_atTop ⌈b/a⌉₊] with X hx
  intro H hh
  have hb : b ≤ X*a := (div_le_iff₀ ha).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hx))
  have hU' : 0 < U := zero_lt_one.trans_le hU
  rw [log_div (by positivity) (by positivity),log_mul (by positivity) hV.ne',
    log_pow,log_pow,Nat.cast_add]
  have ht := mul_le_mul_of_nonneg_right hh (log_nonneg hU)
  unfold b a at hb
  linarith

end Minors
end MockCoefficients
