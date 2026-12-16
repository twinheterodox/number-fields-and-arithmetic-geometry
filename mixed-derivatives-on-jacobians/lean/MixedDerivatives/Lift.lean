module

public import MixedDerivatives.Vanish

@[expose] public section
noncomputable section
namespace MixedDerivatives
open Finset


variable {S K : Type*} [CommRing S] [Field K] {p N : ℕ}
    {D : Derivation ℤ S S} {L : S →+ S} {T : K →+ S} {π : S →+* K}

theorem first_power {t : S} (ht : t^2 = 0) (x h : S) (n : ℕ) :
    (x+t*h)^n = x^n + t * (n * x^(n-1) * h) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,ih,Nat.cast_succ,Nat.add_sub_cancel]
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.add_sub_cancel]
      simp only [pow_succ]
      linear_combination ((↑(n+1) : S) * x^n * h^2)*ht

theorem first_product {t : S} (ht : t^2 = 0) (x h y k : S) :
    (x+t*h)*(y+t*k) = x*y + t*(x*k + h*y) := by
  linear_combination h*k*ht

def slope (N n : ℕ) (X Z : S) : S :=
  2*n*Z*X^(n-1) - N*Z^3*X^(N-1)*X^n

theorem lift_expansion {t : S} (ht : t^2 = 0) (X Z H J : S)
    (hz : Z^2*(X^N-1) = 1) (n : ℕ) :
    let u := X+t*H
    let v := Z+t*J
    2*(v*u^n-Z*X^n) = t*slope N n X Z*H + v*u^n*(v^2*(u^N-1)-1) := by
  dsimp only
  have ht' := first_product ht Z J (X^n) ((n:S)*X^(n-1)*H)
  rw [first_power ht X H n,ht',first_power ht X H N,first_power ht Z J 2]
  rw [show X^N+t*(N*X^(N-1)*H)-1=X^N-1+t*(N*X^(N-1)*H) by ring,
    first_product ht, hz, add_sub_cancel_left 1]
  have hh (A B C : S) : (A+t*B)*(t*C) = t*(A*C) := by linear_combination B*C*ht
  rw [hh]
  unfold slope
  simp only [Nat.cast_ofNat,show 2-1=1 by decide,pow_one]
  linear_combination -2*t*J*X^n*hz

theorem lift_slope (D : Derivation ℤ S S) (X Z B t : S)
    (hz : Z^2*(X^N-1) = 1) (h : D X = t*B) (n : ℕ) :
    2 * D (Z*X^n) = t * slope N n X Z * B := by
  have hh := z_differential D X Z hz
  rw [h] at hh
  unfold slope
  rw [Derivation.leibniz,Derivation.leibniz_pow,h]
  simp only [nsmul_eq_mul,smul_eq_mul]
  linear_combination X^n*hh

theorem twice (L : S →+ S) (v : S) : L (2*v) = 2 * L v := by
  rw [two_mul,map_add,two_mul]


theorem stationary_slope (D : Derivation ℤ S S) (X Z t : S)
    (hX : t * D X = 0) (hZ : t * D Z = 0) (N n : ℕ) : t * D (slope N n X Z) = 0 := by
  have hmul (a b : S) (ha : t * D a = 0) (hb : t * D b = 0) : t * D (a*b) = 0 := by
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    linear_combination a*hb + b*ha
  have hpow (a : S) (k : ℕ) (ha : t * D a = 0) : t * D (a^k) = 0 := by
    rw [Derivation.leibniz_pow,nsmul_eq_mul,smul_eq_mul]
    linear_combination (k:S)*a^(k-1)*ha
  rw [slope,map_sub,mul_sub]
  have h1 := hmul _ _ (hmul _ _ (show t * D (2*n:S) = 0 by rw [two_mul,map_add,Derivation.map_natCast]; simp) hZ)
    (hpow _ (n-1) hX)
  have h2 := hmul _ _ (hmul _ _ (hmul _ _ (show t * D (N:S) = 0 by simp)
    (hpow _ 3 hZ)) (hpow _ (N-1) hX)) (hpow _ n hX)
  rw [h1,h2,sub_self]

theorem Moment.twice_cancel (m : Moment p D L T π) (hp : p.Prime) (ho : Odd p)
    {f : S} (h : 2 * f = 0) : f = 0 := by
  have h₃ : 3 ≤ p := by obtain ⟨u,hu⟩ := ho; have := hp.two_le; omega
  exact m.cancel hp (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) h₃) (by simpa using h)

theorem Moment.exact_quadratic (m : Moment p D L T π) (hp : p.Prime) (ho : Odd p)
    (A H : S) (ha : p * D A = 0) : L (p * A * H * D H) = 0 := by
  apply m.twice_cancel hp ho
  rw [← twice,show 2 * (p * A * H * D H) = D ((p:S)*A*H^2) by
    rw [Derivation.leibniz, Derivation.leibniz_pow, Derivation.leibniz,
      Derivation.map_natCast,smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,
      nsmul_eq_mul,ha,Nat.cast_ofNat,show 2-1=1 by decide]
    ring]
  exact m.exactForm _


theorem Moment.compare (m : Moment p D L T π) (hp : p.Prime) (ho : Odd p)
    (u v B X Z Y H J : S) (hz : Z^2*(X^N-1) = 1)
    (h : D X = p*Y) (hu : u = X+p*H) (hv : v = Z+p*J) (hb : B = Y + D H) (n : ℕ) :
    2 * (L (v*u^n*B) - L (Z*X^n*Y)) = L (v*u^n*(v^2*(u^N-1)-1)*B) := by
  let A := slope N n X Z
  have hx : p * D X = 0 := by rw [h,← mul_assoc,← sq,m.square,zero_mul]
  have hZ : p * D Z = 0 := by
    apply m.twice_cancel hp ho
    rw [mul_left_comm,z_differential D X Z hz]
    linear_combination -(Z^3 * (N:S) * X^(N-1))*hx
  have hc : L (p*A*H*D H) = 0 := m.exact_quadratic hp ho A H (stationary_slope D X Z _ hx hZ N n)
  have hl : 2*(v*u^n-Z*X^n) = p*A*H + v*u^n*(v^2*(u^N-1)-1) := by
    rw [hu,hv]
    exact lift_expansion m.square X Z H J hz n
  have hs : 2 * D (Z*X^n) = (p:S)*A*Y := lift_slope D X Z Y _ hz h n
  have he : 2 * (v*u^n*B - Z*X^n*Y) = v*u^n*(v^2*(u^N-1)-1)*B +
      2*D (Z*X^n*H) + p*A*H*D H := by
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    linear_combination B*hl - H*hs + (2*Z*X^n + p*A*H)*hb
  rw [← map_sub,← twice,he,map_add,map_add,twice,m.exactForm,hc]
  ring

end MixedDerivatives
