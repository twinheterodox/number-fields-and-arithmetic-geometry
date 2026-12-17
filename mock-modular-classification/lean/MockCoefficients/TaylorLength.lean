module

public import MockCoefficients.TaylorWindow
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Minors
open Finset Function Matrix Module
open scoped Classical

open Real Filter
variable {A B L X q : ℕ}

def lengthAt (A X : ℕ) := ⌈(A:ℝ)⁻¹ * X⌉₊

theorem length_le (A X : ℕ) : (lengthAt A X : ℝ) ≤ (A:ℝ)⁻¹ * X + 1 :=
  (Nat.ceil_lt_add_one (by positivity : 0 ≤ (A:ℝ)⁻¹ * X)).le

theorem length_large (hA : 0 < A) : Tendsto (lengthAt A) atTop atTop :=
  tendsto_nat_ceil_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (show (0:ℝ) < (A:ℝ)⁻¹ by positivity))

theorem length_bound (hA : 0 < A) (hb : 2*B ≤ A) (d : ℕ) :
    ∀ᶠ X : ℕ in atTop, d + B * lengthAt A X ≤ X := by
  filter_upwards [eventually_ge_atTop (2*(d+B))] with X hx
  have hx' : 2*((d:ℝ)+B) ≤ X := by exact_mod_cast hx
  have hb' : 2*(B:ℝ) ≤ A := by exact_mod_cast hb
  have ha' : 2*(B:ℝ)*(A:ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv]
    exact (div_le_one (by positivity)).mpr hb'
  have hh := mul_le_mul_of_nonneg_right ha' (Nat.cast_nonneg (α := ℝ) X)
  have he := mul_le_mul_of_nonneg_left (length_le A X) (Nat.cast_nonneg (α := ℝ) B)
  have goal : (d:ℝ) + B * (lengthAt A X:ℝ) ≤ X := by linarith
  exact_mod_cast goal

theorem length_gain (hq : 2 ≤ q) (A r m b X : ℕ) :
    Fintype.card (Window r m × Fin (lengthAt A X+1)) *
        (((b:ℝ)*log q / (2*A)) * X) ≤
      ((b*lengthAt A X : ℕ):ℝ) * saving r m (lengthAt A X) * log q := by
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hl : (A:ℝ)⁻¹ * X ≤ lengthAt A X := Nat.le_ceil _
  rw [window_size,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul]
  let S := (saving r m (lengthAt A X) : ℝ)
  calc
    _ = ((A:ℝ)⁻¹ * X) * ((b:ℝ)*S*log q) := by
      dsimp [S]
      rw [div_eq_mul_inv,_root_.mul_inv_rev]
      ring
    _ ≤ (lengthAt A X:ℝ) * ((b:ℝ)*S*log q) :=
      mul_le_mul_of_nonneg_right hl (mul_nonneg (by unfold S; positivity) (log_nonneg hq'))
    _ = _ := by unfold S; ring

end Minors
end MockCoefficients
