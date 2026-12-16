module

public import MixedDerivatives.Contraction
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Expand

@[expose] public section
noncomputable section
namespace MixedDerivatives
open Finset


namespace Arc
open PowerSeries
variable {K : Type*} [Field K] {p : ℕ} [CharP K p]

theorem nil (hp : p.Prime) (x : K⟦X⟧) : d⁄dX^[p] x = 0 := by
  ext k
  rw [coeff_iterate_derivative, (CharP.cast_eq_zero_iff K p _).mpr
    ((hp.dvd_factorial.mpr le_rfl).trans (Nat.factorial_dvd_ascFactorial _ _)), zero_mul,
    map_zero]

theorem asc (n k : ℕ) : ((p*n+1).ascFactorial k : K) = (k.factorial : K) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.ascFactorial_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_mul,ih]
    simp [add_comm]

theorem any_base {R B : Type*} [CommRing R] [CommRing B] [Algebra B R] [IsDomain R] [CharP R p]
    (hp : p.Prime) (D : Derivation B R R) (x y : R) (e : ℕ) (he : 0 < e) :
    (y^p * x^(e-1)) * D^[p] x - D^[p-1] ((y^p * x^(e-1)) * D x) =
      if p ∣ e then (y * x^(e/p - 1) * D x)^p else 0 :=
  fixed_part hp (D.restrictScalars ℤ) x y e he

theorem select (hp : p.Prime) (x z : K⟦X⟧) (e : ℕ) (he : 0 < e) (k : ℕ) :
    PowerSeries.coeff (p*k+(p-1)) (z^p * x^(e-1) * d⁄dX x) =
      if p ∣ e then (PowerSeries.coeff k (z * x^(e/p-1) * d⁄dX x))^p else 0 := by
  let : Fact p.Prime := ⟨hp⟩
  have hw : ((p-1).factorial : K) = -1 := by
    simpa only [map_natCast,map_neg,map_one] using congrArg (ZMod.castHom (dvd_refl p) K)
      (ZMod.wilsons_lemma p)
  let : CharP K⟦X⟧ p := charP_of_injective_ringHom (f := C) C_injective p
  have h := any_base hp derivative x z e he
  simp only [nil hp,
    mul_zero,zero_sub] at h
  have hh := congrArg (PowerSeries.coeff (p*k)) h
  rw [map_neg,coeff_iterate_derivative,asc,hw,neg_one_mul,neg_neg] at hh
  rw [hh]
  split
  · rw [← map_frobenius_expand p hp.ne_zero,coeff_map,coeff_expand_mul]
    rfl
  · rw [map_zero]

theorem select₂ (hp : p.Prime) (x z : K⟦X⟧) (e : ℕ) (he : 0 < e) :
    PowerSeries.coeff (p^2-1) (z^(p^2) * x^(e-1) * d⁄dX x) =
      if p^2 ∣ e then
        (constantCoeff z * constantCoeff x^(e/(p^2)-1) * PowerSeries.coeff 1 x)^(p^2) else 0 := by
  have hn : p^2-1 = p*(p-1)+(p-1) := by
    have := hp.pos
    have : p ≤ p*p := Nat.le_mul_of_pos_right p hp.pos
    rw [sq,Nat.mul_sub,mul_one]
    omega
  rw [hn, pow_two,pow_mul, select hp _ _ e he]
  by_cases hd : p ∣ e
  · have hm : 0 < e/p := Nat.div_pos (Nat.le_of_dvd he hd) hp.pos
    have hh := select hp x z (e/p) hm 0
    rw [mul_zero,zero_add] at hh
    rw [ite_eq_left hd,hh,Nat.div_div_eq_div_mul,← sq]
    have ht : p ∣ e/p ↔ p^2 ∣ e := by rw [sq,Nat.dvd_div_iff_mul_dvd hd]
    simp only [ht]
    split
    · rw [coeff_zero_eq_constantCoeff_apply,map_mul,map_mul,map_pow,← coeff_zero_eq_constantCoeff_apply (d⁄dX x),
        coeff_derivative, pow_two, pow_mul]
      simp
    rw [zero_pow hp.ne_zero]
  · have hm : ¬ p*p ∣ e := fun h => hd ((dvd_mul_right p p).trans h)
    rw [ite_eq_right hd,ite_eq_right hm]
end Arc

end MixedDerivatives
