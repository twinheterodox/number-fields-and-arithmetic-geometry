module

public import MixedDerivatives.Mixed

@[expose] public section
noncomputable section
namespace MixedDerivatives
open Finset


theorem starting {A R : Type} [CommRing A] [CommRing R] {K : Type} [Field K]
    (p l : ℕ) (D : ℕ → A) (H : ℕ → ℕ) (T : ℕ → A →+ R) (ρ : R →+* K) (d : K)
    (hp : p.Prime) (hc : CartierData p l D H T ρ d) (i : ℕ) (hi : i ≤ l) :
    ρ (T i (∏ j ∈ Ico i (l+1), D j ^ (p-1))) =
      -d * ∏ j ∈ Ico i (l+1), (H j:K) := by
  induction hi using Nat.decreasingInduction with
  | self => simpa using hc.2
  | of_succ i hi ih =>
    let Y := ∏ j ∈ Ico (i+1) (l+1), D j ^ (p-1)
    have hY : D (i+1) ∣ Y := by
      unfold Y
      rw [prod_eq_prod_Ico_succ_bot (show i+1 < l+1 by omega)]
      exact dvd_mul_of_dvd_left (dvd_pow_self _ (by have := hp.two_le; omega)) _
    obtain ⟨X,hX⟩ := hY
    have h := hc.1 i hi X
    rw [← hX] at h; unfold Y at h
    rw [prod_eq_prod_Ico_succ_bot (show i < l+1 by omega),h,ih,
        prod_eq_prod_Ico_succ_bot (show i < l+1 by omega)]
    ring

theorem orbit {A R : Type} [CommRing A] [CommRing R] {K : Type} [Field K]
    (p l : ℕ) [CharP K p] (D : ℕ → A) (H : ℕ → ℕ) (hp : p.Prime)
    (hs : Short p l D H) (hd : (p:A) ∣ D l^p) (v : ℕ) (hv : Long p l D v)
    (T : ℕ → A →+ R) (ρ : R →+* K) (d : K) (hc : CartierData p l D H T ρ d)
    (hp3 : 3 ≤ p) (k : ℕ → ℕ) :
    ∃ y : R, T 0 (∏ i ∈ range (l+1), D i ^ (p-1 + k i * (p^(l+2)-1))) =
      (p:R)^(cost p (range (l+1)) k) * y ∧
      ρ y = -d * (∏ i ∈ range (l+1), (H i:K)) *
        ZMod.castHom (dvd_refl p) K (multiplier p l H v) ^ (∑ i ∈ range (l+1), k i) := by
  have h := starting p l D H T ρ d hp hc 0 (by omega)
  rw [Nat.Ico_zero_eq_range] at h
  obtain ⟨y,ey,hy⟩ := normalized p l D H hp hs hd v hv (range (l+1))
    (fun i hi => Nat.le_of_lt_succ (mem_range.mp hi)) (fun _ => p-1) k
    (by intros; omega) (T 0) ρ
  exact ⟨y,ey,hy.trans (congrArg (fun z => z * _) h)⟩

theorem exact_iff {A R : Type} [CommRing A] [CommRing R] [IsDomain R] {K : Type} [Field K]
    (p l : ℕ) [CharP K p] (D : ℕ → A) (H : ℕ → ℕ) (hp : p.Prime)
    (hs : Short p l D H) (hd : (p:A) ∣ D l^p) (v : ℕ) (hv : Long p l D v)
    (T : ℕ → A →+ R) (ρ : R →+* K) (d : K) (hc : CartierData p l D H T ρ d)
    (hp3 : 3 ≤ p) (k : ℕ → ℕ) (hr : (p:R) ≠ 0) (hk : ∀ a, ρ a = 0 ↔ (p:R) ∣ a)
    (hh : ∀ i ≤ l, (H i:K) ≠ 0) (hu : (v:K) ≠ 0) :
    Exact p (cost p (range (l+1)) k)
      (T 0 (∏ i ∈ range (l+1), D i ^ (p-1 + k i * (p^(l+2)-1)))) ↔ d ≠ 0 := by
  obtain ⟨y,ey,hy⟩ := orbit p l D H hp hs hd v hv T ρ d hc hp3 k
  have hz : ∀ n ≤ l+1, (∏ j ∈ range n, (H j:K)) ≠ 0 :=
    fun n hn => prod_ne_zero_iff.mpr fun j hj => hh j (by have := mem_range.mp hj; omega)
  rw [ey, value p _ ρ hr hk, hy, multiplier, map_mul, map_natCast, map_prod]
  simp only [map_natCast]
  simp [hz _ le_rfl, hz l (by omega), hu]

end MixedDerivatives
