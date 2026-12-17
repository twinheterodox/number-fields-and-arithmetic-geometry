module

public import MockCoefficients.TaylorRadius
public import MockCoefficients.TaylorWindow

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Minors
open Finset Function Matrix Module
open scoped Classical

open Real Filter Monodromy
variable {q C b A : ℕ}

def budget (r C m : ℕ) := C*(4*m+1)*(2*r*m+1)

theorem budget_scale (r C m : ℕ) (hb : 0 < b) :
    budget r C (m*b) ≤ budget r C m*b^2 := by
  unfold budget
  calc
    _ ≤ C*((4*m+1)*b)*((2*r*m+1)*b) := by
      apply Nat.mul_le_mul
      · apply Nat.mul_le_mul_left
        rw [Nat.add_mul,one_mul,mul_assoc]
        exact Nat.add_le_add_left hb _
      · rw [Nat.add_mul,one_mul,mul_assoc (2*r)]
        exact Nat.add_le_add_left hb _
    _ = _ := by ring

theorem eventual_gain {P : ℕ} (hp : 0 < P) (hq : 2 ≤ q) :
    ∀ᶠ b : ℕ in atTop,
      2*(4*log (2*((P*b^2:ℕ):ℝ))+2) < (b:ℝ)*log q := by
  have hq' : 1 < (q:ℝ) := by exact_mod_cast hq
  have hl := log_pos hq'
  have he := log_cost 0 1 (show 0 < log q / 32 by positivity)
  have hP : 0 < (P:ℝ) := by exact_mod_cast hp
  let W := 8 * log (2*P) + 4
  filter_upwards [he,eventually_gt_atTop 0,eventually_gt_atTop ⌈W / (log q/2)⌉₊] with b he' hb hB
  have ha : W < (b:ℝ)*(log q/2) := (div_lt_iff₀ (by positivity)).mp
    ((Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr hB))
  have hh := he' b hb (by omega)
  rw [Nat.cast_one,log_one,zero_add] at hh
  rw [Nat.cast_mul,Nat.cast_pow,← mul_assoc,log_mul (by positivity) (by positivity),log_pow]
  unfold W at ha
  push_cast
  linarith

theorem choose_scale (r : ℕ) (hC : 0 < C) (hq : 2 ≤ q) :
    ∃ b m A : ℕ, 0 < b ∧ m = 4*C*q*b ∧ 2 ≤ A ∧ 2 * budget r C m ≤ A ∧
      2*(4*log (2*(A:ℝ))+2) < (b:ℝ)*log q := by
  let m₀ := 4*C*q
  have h : 0 < budget r C m₀ := by unfold budget; positivity
  obtain ⟨b,hb,he⟩ := ((eventually_gt_atTop 0).and (eventual_gain
    (show 0 < 2*budget r C m₀ by positivity) hq)).exists
  refine ⟨b,m₀*b,2*budget r C m₀*b^2,hb,rfl,?_,?_,he⟩
  · exact le_trans (Nat.le_mul_of_pos_right _ h)
      (Nat.le_mul_of_pos_right _ (pow_pos hb _))
  · rw [mul_assoc 2 (budget r C m₀)]
    exact Nat.mul_le_mul_left _ (budget_scale r C m₀ hb)

end Minors
end MockCoefficients
