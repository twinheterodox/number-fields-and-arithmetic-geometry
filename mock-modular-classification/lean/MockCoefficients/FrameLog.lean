module

public import MockCoefficients.FrameSample
public import MockCoefficients.FrameAgreement

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace FrameSpan
open Finset Function
open scoped Classical

open Minors Monodromy PowerSeries
variable {K : Type} [Field K] {v : (PowerSeries K)ˣ} {P N : PowerSeries K}

def logarithm (v : (PowerSeries K)ˣ) := 1 + v.inv * euler v.val

theorem logarithm_unit (v : (PowerSeries K)ˣ) : IsUnit (logarithm v) := by
  have he : constantCoeff (euler v.val) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply,euler,coeff_mk,Nat.cast_zero,zero_mul]
  rw [isUnit_iff_constantCoeff,logarithm,map_add,map_one,map_mul,he,mul_zero,add_zero]
  exact isUnit_one

def velocity (v : (PowerSeries K)ˣ) := (logarithm_unit v).unit.inv

theorem velocity_left (v : (PowerSeries K)ˣ) : velocity v * logarithm v = 1 :=
  (logarithm_unit v).unit.inv_val

theorem log_factor (hv : X * v.val * P = N) :
    wr P N = N*P*logarithm v := by
  apply mul_left_cancel₀ v.ne_zero
  rw [wr,euler_quotient v hv,logarithm,show v.val * (N*P*(1+v.inv*euler v.val)) =
    N*P*(v.val+(v.val*v.inv)*euler v.val) by ring,v.val_inv,one_mul]

theorem velocity_rule (hv : X * v.val * P = N) :
    wr P N * velocity v = N*P := by
  rw [log_factor hv,mul_assoc,mul_comm (logarithm v),velocity_left,mul_one]

theorem part_velocity (v : (PowerSeries K)ˣ) (h M n : ℕ) (c : ℕ → K) :
    (n+1:PowerSeries K) * part v h M c (n+1) =
      velocity v * (euler (part v h M c n) - h * part v h M c n) - n * part v h M c n := by
  have he := part_rule (v := v) (P := 1) (mul_one (X * v.val)) h M n c
  rw [log_factor (v := v) (P := 1) (mul_one (X * v.val)),mul_assoc (X * v.val * 1)] at he
  have hh := mul_left_cancel₀ (mul_ne_zero (mul_ne_zero X_ne_zero v.ne_zero) one_ne_zero) he
  rw [eq_sub_iff_add_eq,hh,← mul_assoc,velocity_left,one_mul]

end FrameSpan
end MockCoefficients
