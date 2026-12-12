module

public import MixedDerivatives.Circuit

@[expose] public section
noncomputable section
namespace MixedDerivatives
open Finset


theorem lattice {A : Type} [CommRing A] (p l : ℕ) (D : ℕ → A) (H : ℕ → ℕ)
    (hp : p.Prime) (hs : Short p l D H) (hd : (p:A) ∣ D l^p)
    (v : ℕ) (hv : Long p l D v) (s : Finset ℕ) (hi : ∀ i ∈ s, i ≤ l)
    (n k : ℕ → ℕ) (hn : ∀ i ∈ s, 2 ≤ n i) :
    ∃ (a : ℕ) (W : A), (a:ZMod p) = multiplier p l H v ^ (∑ i ∈ s, k i) ∧
      orders D s (shifts p l n k) = (p:A)^(cost p s k) * ((a:A) * orders D s n + p * W) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,0,by simp,by simp [orders,cost]⟩
  | @insert i s he ih =>
    have h := subset_insert i s
    obtain ⟨a,U,ha,hu⟩ := axis p l D H hp hs hd v hv i (hi i (mem_insert_self ..)) (n i) (k i)
      (hn i (mem_insert_self ..))
    obtain ⟨b,V,hb,hv'⟩ := ih (fun j hj => hi j (h hj)) (fun j hj => hn j (h hj))
    refine ⟨a*b,(a:A)*D i^n i*V + U*((b:A)*orders D s n + p*V),?_,?_⟩
    · rw [Nat.cast_mul, ha, hb, sum_insert he, pow_add]
    · have hx : ∀ f, orders D (insert i s) f = D i ^ f i * orders D s f :=
        fun f => prod_insert he
      have hc : cost p (insert i s) k = k i*p^(i+1)+cost p s k := sum_insert he
      rw [hx,hx,hc,show D i ^ shifts p l n k i = _ from hu,hv',Nat.cast_mul,
        pow_add (p:A) (k i*p^(i+1)) (cost p s k)]
      ring

theorem value {R : Type} [CommRing R] [IsDomain R] {K : Type} [Field K]
    (p b : ℕ) (ρ : R →+* K) (hr : (p:R) ≠ 0) (hk : ∀ a, ρ a = 0 ↔ (p:R) ∣ a)
    (x : R) : Exact p b ((p:R)^b * x) ↔ ρ x ≠ 0 := by
  rw [Exact, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ hr), ne_eq, hk]
  exact and_iff_right (dvd_mul_right _ _)

theorem map_mul_nat {A R : Type} [CommRing A] [CommRing R] (T : A →+ R) (n : ℕ) (x : A) :
    T ((n:A)*x) = (n:R)*T x := by
  rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]

theorem normalized {A R : Type} [CommRing A] [CommRing R] {K : Type} [Field K]
    (p l : ℕ) [CharP K p] (D : ℕ → A) (H : ℕ → ℕ) (hp : p.Prime)
    (hs : Short p l D H) (hd : (p:A) ∣ D l^p) (v : ℕ) (hv : Long p l D v)
    (s : Finset ℕ) (hi : ∀ i ∈ s, i ≤ l) (n k : ℕ → ℕ) (hn : ∀ i ∈ s, 2 ≤ n i)
    (T : A →+ R) (ρ : R →+* K) :
    ∃ y : R, T (orders D s (shifts p l n k)) = (p:R)^(cost p s k) * y ∧
      ρ y = ρ (T (orders D s n)) *
        ZMod.castHom (dvd_refl p) K (multiplier p l H v) ^ (∑ i ∈ s, k i) := by
  obtain ⟨a,W,ha,hW⟩ := lattice p l D H hp hs hd v hv s hi n k hn
  refine ⟨(a:R)*T (orders D s n) + (p:R)*T W,?_,?_⟩
  · rw [hW, ← Nat.cast_pow, map_mul_nat, Nat.cast_pow, map_add, map_mul_nat, map_mul_nat]
  · rw [map_add, map_mul, map_mul, map_natCast, map_natCast, CharP.cast_eq_zero K p,
      zero_mul, add_zero, ← map_pow, ← ha, map_natCast, mul_comm]

end MixedDerivatives
