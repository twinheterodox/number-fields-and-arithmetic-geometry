module

public import MixedDerivatives.Definitions

@[expose] public section
noncomputable section
namespace MixedDerivatives
open Finset


theorem initial (R b q n c : ℕ) (hr : 2 ≤ R) (hb : 0 < b) (hq : q = R*b)
    (hn : n < q) (hc : c*(q-1) < b*n) : c*R ≤ n := by
  have hq' : 2 ≤ q := by nlinarith
  have hcb : c < b := by
    by_contra! e
    have h₁ := Nat.mul_le_mul_left b (show n ≤ q-1 by omega)
    have h₂ := Nat.mul_le_mul_right (q-1) e
    omega
  apply Nat.le_of_lt_succ
  refine Nat.lt_of_mul_lt_mul_right (show c*R*b < n.succ*b from ?_)
  rw [Nat.succ_mul, mul_assoc, ← hq, mul_comm n b]
  have h : c*q = c*(q-1)+c := by
    conv_lhs => arg 2; rw [show q = q-1+1 by omega]
    ring
  omega

theorem lower {A : Type} [CommRing A] (p R b q : ℕ) (D u : A) (hr : 2 ≤ R)
    (hb : 0 < b) (hq : q = R*b) (hd : (p:A) ∣ D^R) (hs : Step p q b D u)
    (n c : ℕ) (h : c*(q-1) < b*n) : (p:A)^c ∣ D^n := by
  have hq' : 2 ≤ q := by nlinarith
  have bl : b ≤ q-1 := by nlinarith [Nat.sub_add_cancel (show 1 ≤ q by omega)]
  obtain ⟨V,hV⟩ := hs
  induction n using Nat.strong_induction_on generalizing c with
  | ind n ih =>
    by_cases hn : n < q
    · have e := pow_dvd_pow_of_dvd hd c
      rw [← pow_mul, mul_comm R] at e
      exact e.trans (pow_dvd_pow D (initial R b q n c hr hb hq hn h))
    have hstep : D^n =
        (p:A)^b * u * D^(n-(q-1)) + (p:A)^(b+1) * V * D^(n-q) := by
      calc
        _ = D^q * D^(n-q) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
        _ = _ := by
          conv_lhs => rw [hV]
          rw [add_mul, show n-(q-1) = n-q+1 by omega, pow_succ D]; ring
    rw [hstep]; apply dvd_add
    · by_cases hcb : c ≤ b
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ hcb) _) _
      have e : (c-b)*(q-1) < b*(n-(q-1)) := by
        rw [Nat.sub_mul, Nat.mul_sub b n]
        have := Nat.mul_le_mul_right (q-1) (show b ≤ c by omega)
        omega
      have v := ih (n-(q-1)) (by omega) (c-b) e
      simpa only [← pow_add, Nat.add_sub_of_le (show b ≤ c by omega)] using
        mul_dvd_mul (dvd_mul_right ((p:A)^b) u) v
    · by_cases hcb : c ≤ b+1
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ hcb) _) _
      have e : (c-(b+1))*(q-1) < b*(n-q) := by
        rw [Nat.sub_mul, Nat.mul_sub b n]
        have := Nat.mul_le_mul_right (q-1) (show b+1 ≤ c by omega)
        have hh : b*q ≤ (b+1)*(q-1) := by
          rw [Nat.succ_mul, Nat.mul_sub, mul_one]
          have := Nat.mul_le_mul_left b (show 1 ≤ q by omega)
          omega
        omega
      have v := ih (n-q) (by omega) (c-(b+1)) e
      simpa only [← pow_add, Nat.add_sub_of_le (show b+1 ≤ c by omega)] using
        mul_dvd_mul (dvd_mul_right ((p:A)^(b+1)) V) v

end MixedDerivatives
