module

public import MixedDerivatives.Higher

@[expose] public section
noncomputable section
namespace MixedDerivatives
open Finset

variable {R : Type*} [CommRing R] [IsDomain R] {p : ℕ} [CharP R p]

omit [IsDomain R] in
theorem constant_p (_hp : p.Prime) (D : Derivation ℤ R R) (x : R) :
    D (x^p) = 0 := by
  rw [Derivation.leibniz_pow, nsmul_eq_mul,CharP.cast_eq_zero R p,zero_mul]

theorem monomial_formula (hp : p.Prime) (D : Derivation ℤ R R) (x : R) (e : ℕ)
    (he : 0 < e) :
    x^(e-1) * D^[p] x - D^[p-1] (x^(e-1) * D x) =
      if p ∣ e then (x^(e/p - 1) * D x)^p else 0 := by
  split
  next he' =>
    have hh : 0 < e/p := Nat.div_pos (Nat.le_of_dvd he he') hp.pos
    have ha : x^(e-1) = (x^(e/p-1))^p * x^(p-1) := by
      rw [← pow_mul,← pow_add]
      congr 1
      rw [Nat.sub_mul,Nat.div_mul_cancel he',one_mul]
      have := Nat.le_of_dvd he he'; have := hp.pos
      omega
    rw [ha, mul_assoc _ _ (D x), const_rule D (constant_p hp D _),
      cartier_monomial hp D x,mul_pow]
    ring
  next he' =>
    have hn : (e:R) ≠ 0 := (CharP.cast_eq_zero_iff R p e).not.mpr he'
    apply mul_left_cancel₀ hn
    have h : D^[p] (x^e) = (e:R)*x^(e-1)*D^[p] x := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
      simpa using frobenius_power hp D x k
    have h₁ : D^[p] (x^e) = D^[p-1] (D (x^e)) := by
      rw [← Function.iterate_succ_apply,show (p-1).succ = p by have := hp.pos; omega]
    rw [h₁,Derivation.leibniz_pow,smul_eq_mul,nsmul_eq_mul,const_rule D (by simp)] at h
    rw [mul_sub,← mul_assoc, h,sub_self,mul_zero]

theorem fixed_part (hp : p.Prime) (D : Derivation ℤ R R) (x y : R) (e : ℕ)
    (he : 0 < e) :
    (y^p * x^(e-1)) * D^[p] x - D^[p-1] ((y^p * x^(e-1)) * D x) =
      if p ∣ e then (y * x^(e/p - 1) * D x)^p else 0 := by
  rw [mul_assoc,mul_assoc _ _ (D x),const_rule D (constant_p hp D _),
    ← mul_sub,monomial_formula hp D x e he]
  split <;> simp [mul_assoc,mul_pow]

end MixedDerivatives
