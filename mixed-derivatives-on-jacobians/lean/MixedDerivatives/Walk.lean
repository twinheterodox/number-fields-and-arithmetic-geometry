module

public import MixedDerivatives.Binomial
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section
noncomputable section
namespace MixedDerivatives
open Finset


theorem walk {A : Type} [CommRing A] (p l : ℕ) (D : ℕ → A) (H : ℕ → ℕ)
    (hp : p.Prime) (hs : Short p l D H) (j m b : ℕ) (hj : j ≤ l)
    (i : ℕ) (hi : i ≤ j) (hbig : ∀ t, i ≤ t → t < j → 0 < b →
      ∃ R : ℕ, 2 ≤ R ∧ p^(m+(j-(t+1))) = b*R ∧ (p:A) ∣ D (t+1)^R) :
    ∃ u : ℕ, (u:ZMod p) = ∏ t ∈ Ico i j, (H t : ZMod p) ∧
      (p:A)^(b+1) ∣ D i ^ (p^(m+(j-i))) - (u:A) * D j ^ (p^m) := by
  have : Fact p.Prime := ⟨hp⟩
  induction hi using Nat.decreasingInduction with
  | self => exact ⟨1, by simp, by simp⟩
  | of_succ i hij ih =>
    obtain ⟨v,hv,hv'⟩ := ih (fun t ht => hbig t (by omega))
    obtain ⟨U,hu⟩ := hs i (by omega)
    let e := m+(j-(i+1))
    let y := (H i:A) * D (i+1)
    have hpow : (p:A)^(b+1) ∣ (D i ^ p)^(p^e) - y^(p^e) := by
      by_cases hz : b = 0
      · rw [hz, zero_add, pow_one]
        apply power_difference
        rw [hu, add_sub_cancel_left]; exact dvd_mul_right _ _
      obtain ⟨R,hr,he,hd⟩ := hbig i le_rfl hij (by omega)
      have hy : (p:A) ∣ y^R := by
        unfold y; rw [mul_pow]
        exact dvd_mul_of_dvd_right hd _
      rw [hu, add_comm _ ((p:A)*U)]
      exact short_power p e b R U y hp hr (by omega) he hy
    use H i ^ (p^e) * v
    constructor
    · rw [prod_eq_prod_Ico_succ_bot hij, Nat.cast_mul, Nat.cast_pow, ZMod.pow_card_pow, hv]
    · rw [show m+(j-i) = e+1 by unfold e; omega, pow_succ' p, pow_mul, Nat.cast_mul, Nat.cast_pow]
      have h := dvd_add hpow (dvd_mul_of_dvd_right hv' ((H i:A)^(p^e)))
      change (p:A)^(b+1) ∣ (D i ^ p)^(p^e) - y^(p^e) +
        (H i:A)^(p^e) * (D (i+1)^(p^e) - (v:A) * D j ^ (p^m)) at h
      unfold y at h
      rw [mul_pow, mul_sub, sub_add_sub_cancel, ← mul_assoc] at h
      exact h

end MixedDerivatives
