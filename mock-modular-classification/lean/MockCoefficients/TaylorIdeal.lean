module

public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Minors
open Finset Function
open scoped Classical

variable {R ι : Type} [CommRing R] {q e : ℕ}

/-- In the cyclic group ring the q-th power of the augmentation
generator is divisible by q. -/
theorem cycle_dvd (hq : q.Prime) {x : R} (hx : x^q = 1) :
    (q:R) ∣ (x-1)^q := by
  obtain ⟨r,hr⟩ := exists_add_pow_prime_eq hq (x-1) (1:R)
  rw [sub_add_cancel,hx,one_pow] at hr
  refine ⟨-((x-1)*r),?_⟩
  calc
    (x-1)^q = ((x-1)^q + 1 + (q:R)*(x-1)*1*r) - 1 + (q:R)*(-((x-1)*r)) := by ring
    _ = _ := by rw [← hr,sub_self,zero_add]

theorem cycle_remainder (hq : q.Prime) {x y : R} (hx : x^q = 1) (hy : x-1 ∣ y)
    {n : ℕ} (hn : q*e ≤ n) : (q:R)^e ∣ y^n := by
  have hd := pow_dvd_pow_of_dvd ((cycle_dvd hq hx).trans (pow_dvd_pow_of_dvd hy q)) e
  rw [← pow_mul] at hd
  exact hd.trans (pow_dvd_pow y hn)

/-- The loss from rounding a Taylor index down to a multiple of q
is at most one q per factor. -/
theorem floor_sum (s : Finset ι) (n : ι → ℕ) (hq : 0 < q)
    (h : q*(e+s.card) ≤ ∑ i ∈ s, n i) : e ≤ ∑ i ∈ s, n i / q := by
  have hl : ∑ i ∈ s, n i ≤ ∑ i ∈ s, (q * (n i / q) + q) := by
    apply sum_le_sum
    intro i _
    have h₁ := Nat.mod_add_div (n i) q
    have h₂ := Nat.mod_lt (n i) hq
    rw [add_comm]
    exact h₁.symm.le.trans (Nat.add_le_add_right h₂.le _)
  rw [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,mul_comm s.card] at hl
  rw [Nat.mul_add] at h
  exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right (h.trans hl)) hq

theorem product_remainder (s : Finset ι) (n : ι → ℕ) (v : ι → R) (hq : 0 < q)
    (h : q*(e+s.card) ≤ ∑ i ∈ s, n i)
    (hv : ∀ i ∈ s, (q:R)^(n i/q) ∣ v i) : (q:R)^e ∣ ∏ i ∈ s, v i := by
  apply (pow_dvd_pow (q:R) (floor_sum s n hq h)).trans
  rw [← prod_pow_eq_pow_sum s (fun i => n i / q)]
  exact prod_dvd_prod_of_dvd _ _ hv

end Minors
end MockCoefficients
