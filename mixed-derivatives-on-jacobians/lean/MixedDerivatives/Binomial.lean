module

public import MixedDerivatives.Bounds
public import Mathlib.Data.Nat.Multiplicity
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section
noncomputable section
namespace MixedDerivatives
open Finset


theorem short_power {A : Type} [CommRing A] (p r b R : ℕ) (x y : A)
    (hp : p.Prime) (hr : 2 ≤ R) (hb : 0 < b) (he : p^r = b*R)
    (hy : (p:A) ∣ y^R) :
    (p:A)^(b+1) ∣ ((p:A)*x + y)^(p^r) - y^(p^r) := by
  have hl : b < p^r := by nlinarith
  rw [add_pow, sum_range_succ']
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
    mul_one, add_sub_cancel_right]
  refine dvd_sum fun m hm => ?_
  have hm' := mem_range.mp hm
  rw [mul_pow]
  by_cases h : b+1 ≤ m+1
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (pow_dvd_pow _ h) _) _) _
  have hc : (p:A) ∣ ((p^r).choose (m+1) : A) :=
    Nat.cast_dvd_cast (hp.dvd_choose_pow (by omega) (by omega))
  have e : (b-(m+1))*R ≤ p^r-(m+1) := by
    rw [he, Nat.sub_mul]
    exact Nat.sub_le_sub_left (by nlinarith) _
  have hd : (p:A)^(b-(m+1)) ∣ y^(p^r-(m+1)) := by
    have h₁ := pow_dvd_pow_of_dvd hy (b-(m+1))
    rw [← pow_mul, mul_comm R] at h₁
    exact h₁.trans (pow_dvd_pow _ e)
  rw [pow_succ (p:A) b]
  apply mul_dvd_mul _ hc
  have ht := mul_dvd_mul (dvd_mul_right ((p:A)^(m+1)) (x^(m+1))) hd
  rwa [← pow_add, Nat.add_sub_of_le (by omega : m+1 ≤ b)] at ht

theorem power_difference {A : Type} [CommRing A] (p n : ℕ) (x y : A)
    (h : (p:A) ∣ x - y) : (p:A) ∣ x^n - y^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show x^(n+1) - y^(n+1) = (x^n-y^n)*x + y^n*(x-y) by ring]
    exact dvd_add (dvd_mul_of_dvd_left ih _) (dvd_mul_of_dvd_right h _)

end MixedDerivatives
