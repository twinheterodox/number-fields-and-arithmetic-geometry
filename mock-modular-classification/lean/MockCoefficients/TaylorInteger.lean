module

public import MockCoefficients.TaylorIdeal
public import Mathlib.RingTheory.Binomial

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Minors
open Finset Function
open scoped Classical

variable {R : Type} [CommRing R]

def expansion (i : ℤ) (y : R) (N : ℕ) : R :=
  ∑ n ∈ range N, ((Ring.choose i n : ℤ) : R) * y^n

theorem expansion_succ (i : ℤ) (y : R) (N : ℕ) :
    expansion i y (N+1) = expansion i y N + ((Ring.choose i N : ℤ) : R) * y^N :=
  sum_range_succ _ _

theorem expansion_step (i : ℤ) (y : R) (N : ℕ) :
    expansion (i+1) y (N+1) = expansion i y (N+1) + y * expansion i y N := by
  induction N with
  | zero => simp [expansion]
  | succ N ih =>
    rw [expansion_succ (i+1) y (N+1),ih,expansion_succ i y (N+1),
      Ring.choose_succ_succ,Int.cast_add,expansion_succ i y N,pow_succ]
    ring

def errorTerm (u : Rˣ) (i : ℤ) (N : ℕ) :=
  ((u ^ i : Rˣ) : R) - expansion i ((u:R) - 1) N

theorem error_step (u : Rˣ) (i : ℤ) (N : ℕ) :
    errorTerm u (i+1) (N+1) = (u:R) * errorTerm u i (N+1) +
      ((u:R)-1)^(N+1) * ((Ring.choose i N : ℤ) : R) := by
  unfold errorTerm
  rw [zpow_add,zpow_one,Units.val_mul,expansion_step,expansion_succ i _ N,pow_succ]
  ring

theorem error_dvd (u : Rˣ) (i : ℤ) (N : ℕ) :
    ((u:R)-1)^N ∣ errorTerm u i N := by
  cases N with
  | zero => simp
  | succ N =>
    refine Int.induction_on i ?_ ?_ ?_
    · simp [errorTerm,expansion,sum_range_succ',Ring.choose_zero_succ]
    · intro n ih
      rw [error_step]
      exact dvd_add (ih.mul_left _) (dvd_mul_right ..)
    · intro n ih
      have hd := error_step u (-(n:ℤ)-1) N
      rw [sub_add_cancel] at hd
      rw [hd] at ih
      have ht := (dvd_add_left (dvd_mul_right (((u:R)-1)^(N+1)) ((Ring.choose (-(n:ℤ)-1) N : ℤ) : R))).mp ih
      have hu := ht.mul_left ((u⁻¹ : Rˣ) : R)
      rwa [← mul_assoc,Units.inv_mul,one_mul] at hu

theorem cycle_expansion {q e N : ℕ} (hq : q.Prime) {x : R} (hx : x^q = 1)
    (u : Rˣ) (hy : x-1 ∣ (u:R)-1) (i : ℤ) (hn : q*e ≤ N) :
    (q:R)^e ∣ ((u ^ i : Rˣ) : R) - expansion i ((u:R)-1) N :=
  (cycle_remainder hq hx hy hn).trans (error_dvd u i N)

end Minors
end MockCoefficients
