module

public import MixedDerivatives.Starting

@[expose] public section
noncomputable section
namespace MixedDerivatives
open Finset


theorem row {A R : Type} [CommRing A] [CommRing R] {K : Type} [Field K]
    (p : ℕ) [CharP K p] (D : ℕ → A) (H : ℕ → ℕ) (hs : Short p 1 D H)
    (j : ℕ) (hj : j < p) (T : A →+ R) (ρ : R →+* K) :
    ρ (T (D 0 ^ (p*j) * D 1 ^ (p-1-j))) =
      (H 0 : K)^j * ρ (T (D 1 ^ (p-1))) := by
  obtain ⟨U,hU⟩ := hs 0 (by decide)
  have h : (p:A) ∣ D 0^p - (H 0:A)*D 1 := by
    rw [hU, add_sub_cancel_left]; exact dvd_mul_right _ _
  have e := dvd_mul_of_dvd_left (power_difference _ j _ _ h) (D 1^(p-1-j))
  rw [sub_mul, ← pow_mul, mul_pow, mul_assoc, ← pow_add,
    Nat.add_sub_of_le (show j ≤ p-1 by omega), ← Nat.cast_pow] at e
  obtain ⟨W,hW⟩ := e
  rw [sub_eq_iff_eq_add.mp hW, map_add, map_mul_nat, map_mul_nat, map_add, map_mul,
    map_natCast, CharP.cast_eq_zero K p, zero_mul, zero_add, map_mul, map_natCast, Nat.cast_pow]

theorem genus_three {A R : Type} [CommRing A] [CommRing R] {K : Type} [Field K]
    (p : ℕ) [CharP K p] (D : ℕ → A) (H : ℕ → ℕ) (hp : p.Prime)
    (hs : Short p 1 D H) (hd : (p:A) ∣ D 1^p) (v : ℕ) (hv : Long p 1 D v)
    (T : A →+ R) (ρ : R →+* K) (B : K) (hB : ρ (T (D 1 ^ (p-1))) = -B)
    (j k m : ℕ) (hj : 1 ≤ j) (hj' : j+3 ≤ p) :
    ∃ y : R, T (D 0 ^ (p*j + k*(p^3-1)) * D 1 ^ (p-1-j + m*(p^3-1))) =
      (p:R)^(k*p + m*p^2) * y ∧ ρ y = -(H 0 : K)^j * B * ((v:K)*H 0)^(k+m) := by
  let n := fun i : ℕ => if i = 0 then p*j else p-1-j
  let r := fun i : ℕ => if i = 0 then k else m
  have hn : ∀ i ∈ range 2, 2 ≤ n i := by
    intro i _; unfold n; split
    · exact hp.two_le.trans (Nat.le_mul_of_pos_right p hj)
    · omega
  obtain ⟨y,hy,hy'⟩ := normalized p 1 D H hp hs hd v hv (range 2)
    (fun i hi => Nat.le_of_lt_succ (mem_range.mp hi)) n r hn T ρ
  simp only [orders, cost, shifts, multiplier, Finset.prod_range_succ, Finset.sum_range_succ,
    prod_range_zero, sum_range_zero, n, r, ↓reduceIte, zero_add, one_mul, one_ne_zero,
    pow_one, map_mul, map_natCast] at hy hy'
  refine ⟨y,hy,?_⟩
  rw [hy', row p D H hs j (by omega) T ρ, hB]
  ring

end MixedDerivatives
