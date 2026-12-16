module

public import MixedDerivatives.TopAction

@[expose] public section
noncomputable section
namespace MixedDerivatives
open Finset


namespace Jet
open PowerSeries
variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R] {p : ℕ} {D : Derivation ℤ R R}
local notation "cf" => PowerSeries.coeff

omit [IsDomain R] [CharZero R] in
theorem cut_eq {x y : R⟦X⟧} (h : ∀ k < p^2, cf k x = cf k y) : cut p x = cut p y := by
  have hd : X^(p^2) ∣ x-y := X_pow_dvd_iff.mpr (fun k hk => by rw [map_sub,h k hk,sub_self])
  obtain ⟨w,hw⟩ := hd
  rw [← sub_eq_zero,← map_sub,hw,map_mul,high_zero,zero_mul]

theorem Smooth.constant_series (s : Smooth p D) {x : R} (h : D x = 0) :
    s.taylor x = C x := by
  ext k
  rw [coeff_C]
  by_cases h0 : k = 0
  · subst k; rw [s.coeff_zero,ite_eq_left rfl]
  rw [ite_eq_right h0]
  by_cases hk : k < p^2
  · apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k) : (k.factorial:R) ≠ 0)
    rw [s.coeff_low _ hk,mul_zero]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
    rw [Function.iterate_succ_apply,h,Function.iterate_fixed (map_zero D)]
  exact s.coeff_high x (by omega)

def Smooth.arc (s : Smooth p D) : R →+* S R p where
  toFun x := cut p (s.taylor x)
  map_zero' := by rw [s.constant_series (map_zero D),map_zero,map_zero]
  map_one' := by rw [s.constant_series D.map_one_eq_zero,map_one,map_one]
  map_mul' x y := by rw [← map_mul]; exact cut_eq (s.coeff_prod x y)
  map_add' x y := by
    rw [← map_add]
    apply cut_eq
    intro k hk
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k) : (k.factorial:R) ≠ 0)
    rw [map_add, mul_add,s.coeff_low _ hk,s.coeff_low _ hk,s.coeff_low _ hk]
    simpa only [pow_apply_eq_iterate] using!
      map_add ((D.toLinearMap : Module.End ℤ R)^k) x y

theorem Smooth.arc_apply (s : Smooth p D) (x : R) : s.arc x = cut p (s.taylor x) := rfl

omit [IsDomain R] [CharZero R] in
theorem Smooth.first (s : Smooth p D) (x : R) : cf 1 (s.taylor x) = D x := by
  simpa using s.coeff_low x (Nat.one_lt_pow (by decide : (2:ℕ) ≠ 0) s.prime.one_lt)

theorem Smooth.motion (s : Smooth p D) (x : R) (k : ℕ) (hk : k+1 < p^2) :
    cf k (d⁄dX (s.taylor x)) = cf k (s.taylor (D x)) := by
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k) : (k.factorial:R) ≠ 0)
  rw [coeff_derivative, s.coeff_low _ (show k < p^2 by omega),
    ← Function.iterate_succ_apply,← s.coeff_low x hk,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  ring

def Smooth.boundary (s : Smooth p D) (x : R) := cf (p^2-1) (s.taylor (D x))

theorem Smooth.velocity (s : Smooth p D) (x : R) :
    s.arc (D x) = diff R p (s.arc x) + cut p (C (s.boundary x) * X^(p^2-1)) := by
  rw [s.arc_apply,s.arc_apply,diff_cut,← map_add]
  apply cut_eq
  intro k hk
  rw [map_add,coeff_C_mul_X_pow]
  by_cases hh : k = p^2-1
  · subst k
    rw [coeff_derivative,s.coeff_high x (by omega : p^2 ≤ p^2-1+1),zero_mul,zero_add]
    simp [boundary]
  rw [s.motion _ _ (by omega)]
  simp [hh]
end Jet

end MixedDerivatives
