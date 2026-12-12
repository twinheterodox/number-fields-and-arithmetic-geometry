module

public import MixedDerivatives.Bounds
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section
noncomputable section
namespace MixedDerivatives
open Finset


theorem coeff_unit (p N i j : ℕ) (hp : p.Prime) (h : N < p) (hi : i < N)
    (hj : 1 ≤ j) (hg : 2*j < N) (he : i ≡ p*j [MOD N]) :
    coeff p N i j ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hj' : i ≤ p*j := by nlinarith
  have hd := he.dvd'
  let t := (p*j-i)/N
  let m := (p-1)/2
  have ht : t ≤ m := by
    have ht' : t*N = p*j-i := Nat.div_mul_cancel hd
    have hu : 2*t*N < p*N := by
      rw [mul_assoc, ht']
      have hb := Nat.mul_lt_mul_of_pos_left hg hp.pos
      nlinarith [Nat.sub_le (p*j) i]
    have hlt : 2*t < p := Nat.lt_of_mul_lt_mul_right hu
    unfold m; omega
  have hc : (m.choose t : ZMod p) ≠ 0 := by
    rw [ne_eq, CharP.cast_eq_zero_iff (ZMod p) p]
    intro e
    have hd' := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left e t.factorial) (m-t).factorial
    rw [Nat.choose_mul_factorial_mul_factorial ht, hp.dvd_factorial] at hd'
    have := hp.two_le; unfold m at hd'; omega
  unfold coeff
  dsimp only
  rw [ite_eq_left (And.intro hj' (And.intro hd ht))]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hc

theorem doubling (p h j : ℕ) (hh : 2 ≤ h) (hp : p.Prime)
    (hn : 2^(h+1)-1 < p) (he : p ≡ 2 [MOD 2^(h+1)-1]) (hj : j < h) :
    coeff p (2^(h+1)-1) (2^(j+1)) (2^j) ≠ 0 := by
  have hb : 2^h < 2^(h+1)-1 := by
    have ht : 2^2 ≤ (2:ℕ)^h := Nat.pow_le_pow_right (by decide) hh
    rw [pow_succ]; omega
  have h₁ := lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) hj) hb
  refine coeff_unit _ _ _ _ hp hn h₁ (Nat.one_le_pow _ _ (by decide)) ?_ ?_
  · rwa [← pow_succ']
  · rw [pow_succ' 2 j]; exact he.symm.mul_right _

theorem eleven_coeff : coeff 11 7 1 2 = 10 ∧ coeff 11 7 4 1 = 5 ∧
    -(coeff 11 7 1 2) * coeff 11 7 4 1 = 5 ∧
    coeff 11 7 1 2 * 7 = 4 := by
  decide

theorem seventeen_coeff :
    -(coeff 17 15 2 1 * coeff 17 15 4 2 * coeff 17 15 8 4) = 6 := by
  decide

end MixedDerivatives
