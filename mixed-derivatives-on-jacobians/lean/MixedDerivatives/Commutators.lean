module

public import MixedDerivatives.Definitions
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.NumberTheory.Wilson

@[expose] public section
noncomputable section
namespace MixedDerivatives
open Finset

variable {R : Type*} [CommRing R]

def bracket (x : R) (f : R → R) (y : R) := f (x*y) - x * f y

theorem bracket_mul (x : R) (D : Derivation ℤ R R) (f : R → R) (n : ℕ) (y : R) :
    (bracket x)^[n+1] (D ∘ f) y =
      D ((bracket x)^[n+1] f y) + (n+1 : R) * D x * (bracket x)^[n] f y := by
  induction n generalizing y with
  | zero =>
    simp only [Function.iterate_succ_apply',Function.iterate_zero_apply,bracket,Function.comp_apply,
      map_sub,Derivation.leibniz,smul_eq_mul,Nat.cast_zero]
    ring
  | succ n ih =>
    rw [Function.iterate_succ_apply' (bracket x) (n+1),bracket,ih,ih]
    rw [Function.iterate_succ_apply' (bracket x) (n+1),bracket,map_sub,Derivation.leibniz,
      smul_eq_mul,smul_eq_mul, Nat.cast_succ]
    simp only [Function.iterate_succ_apply' (bracket x) n, bracket]
    ring

theorem bracket_top (x : R) (D : Derivation ℤ R R) (n : ℕ) (y : R) :
    (bracket x)^[n] (D^[n]) y = n.factorial * (D x)^n * y := by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    have he (z : R) : (bracket x)^[n+1] (D^[n]) z = 0 := by
      rw [Function.iterate_succ_apply',bracket,ih,ih]; ring
    rw [Function.iterate_succ' (D : R → R), bracket_mul, he, map_zero,ih,
      Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]; ring

theorem bracket_eval (x : R) (f : R → R) (y : R) (n : ℕ)
    (h : ∀ i < n, f (x^i * y) = x^i * f y) (hn : 0 < n) :
    (bracket x)^[n] f y = f (x^n*y) - x^n * f y := by
  induction n generalizing y with
  | zero => omega
  | succ n ih =>
    by_cases he : n = 0
    · subst n; simp [bracket]
    have hxy := h 1 (by omega)
    rw [pow_one] at hxy
    have hh (i : ℕ) (hi : i < n) : f (x^i*(x*y)) = x^i*f (x*y) := by
      rw [hxy,← mul_assoc,← mul_assoc,← pow_succ,h (i+1) (by omega)]
    rw [Function.iterate_succ_apply',bracket, ih _ hh (by omega),
      ih _ (fun i hi => h i (by omega)) (by omega),h n (by omega),
      hxy,pow_succ,mul_assoc]
    ring

end MixedDerivatives
