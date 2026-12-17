module

public import MockCoefficients.MinorHeight
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Minors
open Finset Function Matrix Module
open scoped Classical

open Real Filter
variable {C T X d r : ℕ} {α β : ℝ}

theorem factorial_log (T : ℕ) : log (Nat.factorial T) ≤ T * log T := by
  have h : (Nat.factorial T : ℝ) ≤ (T:ℝ)^T := by exact_mod_cast Nat.factorial_le_pow T
  have hp : 0 < (Nat.factorial T : ℝ) := by exact_mod_cast Nat.factorial_pos T
  exact (log_le_log hp h).trans_eq (log_pow _ _)

theorem log_cost (d C : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ T : ℕ, 0 < T → T ≤ X+d+1 →
      log C + log T ≤ ε * X := by
  let A := log C + log (d+2 : ℝ)
  have h : ∀ᶠ X : ℕ in atTop, ‖log (X:ℝ)‖ ≤ ε/2 * ‖(X:ℝ)‖ :=
    tendsto_natCast_atTop_atTop.eventually (isLittleO_log_id_atTop.bound (half_pos hε))
  filter_upwards [h,eventually_ge_atTop 1,eventually_ge_atTop ⌈A / (ε / 2)⌉₊] with X hx hx1 hX
  have hx' : (1:ℝ) ≤ X := by exact_mod_cast hx1
  have ha : A ≤ (X:ℝ) * (ε / 2) :=
    (div_le_iff₀ (half_pos hε)).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hX))
  rw [Real.norm_of_nonneg (log_nonneg hx'),Real.norm_of_nonneg (by positivity)] at hx
  intro T hT htx
  have ht : (T:ℝ) ≤ (d+2:ℝ)*X := by
    have he : (T:ℝ) ≤ X+(d:ℝ)+1 := by exact_mod_cast htx
    nlinarith [mul_le_mul_of_nonneg_left hx' (Nat.cast_nonneg (α := ℝ) d)]
  have hlog := log_le_log (by positivity) ht
  rw [log_mul (by positivity) (by positivity)] at hlog
  unfold A at ha
  linarith

theorem margin (d C : ℕ) (hr : 0 < r) (hgap : β < α) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ X : ℕ in atTop, ∀ T : ℕ, 0 < T → T ≤ X+d+1 →
      ∀ U : ℝ, log U ≤ β * X →
        T * (log C + r * (δ * X)) + log (Nat.factorial T) + T * log U ≤
          T * (α * X) := by
  let ε := (α-β)/2
  have he : 0 < ε := half_pos (sub_pos.mpr hgap)
  refine ⟨ε/r,by positivity,?_⟩
  filter_upwards [log_cost d C he] with X hX
  intro T ht hx U hu
  have hrt : (r:ℝ) * (ε/r * X) = ε * X := by
    rw [← mul_assoc,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hr.ne')]
  rw [hrt]
  refine (add_le_add (add_le_add le_rfl (factorial_log T)) le_rfl).trans ?_
  rw [← mul_add,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h' := hX T ht hx
  unfold ε at *
  linarith

end Minors
end MockCoefficients
