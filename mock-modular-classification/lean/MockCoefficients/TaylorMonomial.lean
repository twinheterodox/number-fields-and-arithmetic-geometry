module

public import MockCoefficients.TaylorFilter

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Minors
open Finset Function
open scoped Classical

open PowerSeries
variable {R : Type} [CommRing R] {q : ℕ}

theorem tag_constant (q : ℕ) (c : R) :
    tag q (C c) = PowerSeries.map (neutral R q) (C c) := by
  ext n
  rw [tag,RingHom.comp_apply,coeff_rescale,map_C]
  by_cases hn : n = 0
  · rw [hn,pow_zero,one_mul]
  · rw [coeff_C_of_ne_zero hn,mul_zero]

theorem tag_variable (R : Type) [CommRing R] (q : ℕ) :
    tag q (X : PowerSeries R) = (rotate R q).val * X := by
  rw [tag,RingHom.comp_apply,map_X,rescale_X]
  rfl

def localTerm (v : (PowerSeries R)ˣ) (h m : ℕ) (c : R) :=
  C c * X^m * (v ^ ((m:ℤ)-h)).val

theorem ratio_identity {A : Type} [CommRing A] (a b c : Aˣ) (m h : ℕ) :
    (a⁻¹).val ^ h * (a.val ^ m * (b ^ ((m:ℤ)-h)).val) =
      (c ^ ((m:ℤ)-h)).val * ((a * b * c⁻¹) ^ ((m:ℤ)-h)).val := by
  have he : (a⁻¹) ^ h * (a ^ m * b ^ ((m:ℤ)-h)) =
      c ^ ((m:ℤ)-h) * (a * b * c⁻¹) ^ ((m:ℤ)-h) := by
    rw [← mul_zpow,show c * (a*b*c⁻¹) = a*b by rw [mul_comm c, mul_assoc, inv_mul_cancel, mul_one],mul_zpow,zpow_sub a,zpow_natCast,
      zpow_natCast,inv_pow]
    ac_rfl
  simpa only [Units.val_mul,Units.val_pow_eq_pow_val] using congrArg Units.val he

theorem tag_term (v : (PowerSeries R)ˣ) (h m q : ℕ) (c : R) :
    polarTag q h (localTerm v h m c) =
      PowerSeries.map (neutral R q) (localTerm v h m c) *
        ((displacement q v) ^ ((m:ℤ)-h)).val := by
  have he := ratio_identity (rotate R q) (Units.map (tag q).toMonoidHom v)
    (Units.map (PowerSeries.map (neutral R q)).toMonoidHom v) m h
  rw [← map_zpow,← map_zpow] at he
  unfold polarTag localTerm
  rw [map_mul,map_mul,map_pow,tag_constant,tag_variable,mul_pow,
    map_mul (PowerSeries.map (neutral R q)),map_mul (PowerSeries.map (neutral R q)),
    map_pow (PowerSeries.map (neutral R q)),map_X]
  change ((rotate R q)⁻¹).val ^ h * ((rotate R q).val ^ m *
    tag q (v ^ ((m:ℤ)-h)).val) = PowerSeries.map (neutral R q) (v ^ ((m:ℤ)-h)).val *
      ((displacement q v) ^ ((m:ℤ)-h)).val at he
  rw [mul_assoc (_ * X^m) _ _,← he]
  ring

end Minors
end MockCoefficients
