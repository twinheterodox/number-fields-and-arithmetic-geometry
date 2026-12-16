module

public import MixedDerivatives.Commutators
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Choose.Dvd

@[expose] public section
noncomputable section
namespace MixedDerivatives
open Finset

variable {R : Type*} [CommRing R]

theorem product_rule (D : Derivation ℤ R R) (n : ℕ) (x y : R) :
    D^[n] (x*y) = ∑ ij ∈ antidiagonal n, n.choose ij.1 • (D^[ij.1] x * D^[ij.2] y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul (fun i j => D^[i] x * D^[j] y) n]
    simp only [Function.iterate_succ_apply', ih, map_sum, map_nsmul, Derivation.leibniz,
      smul_eq_mul,smul_add,sum_add_distrib,add_right_inj]
    apply sum_congr rfl
    rintro ⟨i,j⟩ hij
    rw [Nat.choose_symm_of_eq_add (mem_antidiagonal.mp hij).symm, mul_comm (D^[j] y)]

theorem product_range (D : Derivation ℤ R R) (n : ℕ) (x y : R) :
    D^[n] (x*y) = ∑ i ∈ range (n+1), n.choose i • (D^[i] x * D^[n-i] y) := by
  rw [product_rule]
  exact Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => n.choose i • (D^[i] x * D^[j] y)) n

variable {p : ℕ} [CharP R p]

theorem frobenius_rule (hp : p.Prime) (D : Derivation ℤ R R) (x y : R) :
    D^[p] (x*y) = x * D^[p] y + D^[p] x * y := by
  rw [product_range,sum_range_succ,sum_eq_single_of_mem 0 (mem_range.mpr hp.pos)]
  · simp
  intro i hi hne
  rw [nsmul_eq_mul,(CharP.cast_eq_zero_iff R p _).mpr (hp.dvd_choose_self hne (mem_range.mp hi)),zero_mul]

theorem frobenius_power (hp : p.Prime) (D : Derivation ℤ R R) (x : R) (n : ℕ) :
    D^[p] (x^(n+1)) = (n+1:R)*x^n * D^[p] x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ _ (n+1), frobenius_rule hp, ih, pow_succ, Nat.cast_succ]
    ring

theorem const_rule (D : Derivation ℤ R R) {x : R} (h : D x = 0) (y : R) (n : ℕ) :
    D^[n] (x*y) = x * D^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply',ih,Derivation.leibniz,h,
      mul_zero,smul_eq_mul,add_zero]

theorem early_power [IsDomain R] (hp : p.Prime) (D : Derivation ℤ R R) (x : R)
    (i : ℕ) (hi : i < p-1) :
    D^[p-1] (x^i * D x) = x^i * D^[p] x := by
  have hn : (i+1:R) ≠ 0 := by
    rw [← Nat.cast_add_one, ne_eq, CharP.cast_eq_zero_iff _ p]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  apply mul_left_cancel₀ hn
  have h := frobenius_power hp D x i
  have hc : D (i+1:R) = 0 := by simp
  have h₁ : D^[p] (x^(i+1)) = D^[p-1] (D (x^(i+1))) := by
    rw [← Function.iterate_succ_apply, show (p-1).succ = p by have := hp.pos; omega]
  rw [h₁,Derivation.leibniz_pow, Nat.add_sub_cancel,smul_eq_mul,nsmul_eq_mul,
      Nat.cast_succ, const_rule D hc,mul_assoc] at h
  exact h

/-- The exceptional term in the elementary contraction formula. -/
theorem cartier_monomial [IsDomain R] (hp : p.Prime) (D : Derivation ℤ R R) (x : R) :
    D^[p-1] (x^(p-1) * D x) = x^(p-1) * D^[p] x - (D x)^p := by
  have : Fact p.Prime := ⟨hp⟩
  have hw : ((p-1).factorial : R) = -1 := by
    simpa only [map_natCast,map_neg,map_one] using congrArg (ZMod.castHom (dvd_refl p) R)
      (ZMod.wilsons_lemma p)
  have e (i : ℕ) (hi : i < p-1) : D^[p-1] (x^i * D x) = x^i * D^[p-1] (D x) := by
    rw [early_power hp D x i hi,← Function.iterate_succ_apply,show (p-1).succ = p by have := hp.pos; omega]
  have h := bracket_top x D (p-1) (D x)
  rw [bracket_eval _ _ _ _ e (by have := hp.two_le; omega),hw,
    ← Function.iterate_succ_apply, show (p-1).succ = p by have := hp.pos; omega,
    mul_assoc, ← pow_succ, Nat.sub_add_cancel hp.pos] at h
  linear_combination h

end MixedDerivatives
