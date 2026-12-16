module

public import MixedDerivatives.TopFactorial
public import MixedDerivatives.Carry

@[expose] public section
noncomputable section
namespace MixedDerivatives
open Finset


namespace Jet
variable {R : Type*} [CommRing R] {p : ℕ}

structure Smooth (p : ℕ) (D : Derivation ℤ R R) : Prop where
  prime : p.Prime
  odd : Odd p
  localUnits : ∀ a : ℕ, ¬p ∣ a → IsUnit (a:R)
  step : ∀ x, (p:R) ∣ D^[p] x

variable {D : Derivation ℤ R R}

theorem iter_nat (D : Derivation ℤ R R) (n k : ℕ) (x : R) :
    D^[k] (n * x) = n * D^[k] x := const_rule D (D.map_natCast n) x k

theorem Smooth.iter_dvd (s : Smooth p D) (k : ℕ) (x : R) :
    (p:R)^(k/p) ∣ D^[k] x := by
  have h (n : ℕ) (y : R) : (p:R)^n ∣ D^[p*n] y := by
    induction n generalizing y with
    | zero => simp
    | succ n ih =>
      obtain ⟨z,hz⟩ := s.step y
      rw [Nat.mul_succ, Function.iterate_add_apply,hz,iter_nat,pow_succ']
      exact mul_dvd_mul_left _ (ih z)
  have he := h (k/p) (D^[k%p] x)
  rwa [← Function.iterate_add_apply,Nat.div_add_mod] at he

theorem Smooth.integral (s : Smooth p D) {k : ℕ} (hk : k < p^2) (x : R) :
    (k.factorial:R) ∣ D^[k] x := by
  have hm := fact_lower s.prime k hk
  have hf : FiniteMultiplicity p k.factorial :=
    Nat.finiteMultiplicity_iff.mpr ⟨s.prime.ne_one,Nat.factorial_pos k⟩
  have hp := pow_multiplicity_dvd p k.factorial
  rw [hm] at hp
  obtain ⟨b,hb⟩ := hp
  have hh : ¬p ∣ b := by
    intro h
    have hh := hf.not_pow_dvd_of_multiplicity_lt (m := k/p+1) (by rw [hm];omega)
    apply hh
    rw [pow_succ,hb]
    exact mul_dvd_mul_left _ h
  rw [hb,Nat.cast_mul,Nat.cast_pow]
  exact (associated_mul_unit_right _ _ (s.localUnits _ hh)).dvd_iff_dvd_left.mp (s.iter_dvd k x)

def Smooth.taylor (s : Smooth p D) (x : R) : PowerSeries R :=
  PowerSeries.mk fun k => if h : k < p^2 then (s.integral h x).choose else 0

theorem Smooth.coeff_low (s : Smooth p D) (x : R) {k : ℕ} (h : k < p^2) :
    (k.factorial:R) * PowerSeries.coeff k (s.taylor x) = D^[k] x := by
  rw [taylor,PowerSeries.coeff_mk,dite_eq_left h]
  exact (s.integral h x).choose_spec.symm

theorem Smooth.coeff_high (s : Smooth p D) (x : R) {k : ℕ} (h : p^2 ≤ k) :
    PowerSeries.coeff k (s.taylor x) = 0 := by
  rw [taylor,PowerSeries.coeff_mk,dite_eq_right (by omega)]

theorem Smooth.top_dvd (s : Smooth p D) (x : R) : (p:R)^p ∣ D^[p^2] x := by
  have h := s.iter_dvd (p^2) x
  rwa [sq,Nat.mul_div_cancel _ s.prime.pos,← sq] at h

def Smooth.top (s : Smooth p D) (x : R) := (s.top_dvd x).choose

theorem Smooth.eq_top (s : Smooth p D) (x : R) :
    D^[p^2] x = (p:R)^p * s.top x := (s.top_dvd x).choose_spec
end Jet

end MixedDerivatives
