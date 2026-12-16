module

public import MixedDerivatives.Coefficients

@[expose] public section
noncomputable section
namespace MixedDerivatives
open Finset

theorem avoids (p N j r t : ℕ) (hp : p.Prime) (h : N < p) (hj : 0 < j) (hj' : 2*j < N)
    (hr : N < 2*r) (hr' : r < N) (he : j ≡ p*r [MOD N]) (ht : t ≤ (p-1)/2) :
    (j:ZMod p) + t*N ≠ 0 := by
  have hn : 0 < N := by omega
  rw [← Nat.cast_mul, ← Nat.cast_add, ne_eq, CharP.cast_eq_zero_iff _ p]
  rintro ⟨k,hk⟩
  have hm : p*k ≡ p*r [MOD N] := by
    rw [← hk]
    exact Nat.ModEq.trans (by simp [Nat.ModEq]) he
  have hc : N.Coprime p := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hn h)).symm
  have hk' : 2*k < N := by
    apply Nat.lt_of_mul_lt_mul_left _ (a := p)
    have hx : 2*t+1 ≤ p := by omega
    nlinarith [Nat.mul_le_mul_right N hx]
  have hkr := Nat.ModEq.cancel_left_of_coprime hc hm
  have hkr' : k = r := by
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt (show k < N by omega), Nat.mod_eq_of_lt hr'] using hkr
  omega

end MixedDerivatives
