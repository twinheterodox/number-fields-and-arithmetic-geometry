module

public import Adelic.Traces

@[expose] public section
noncomputable section
namespace Adelic.Signed
open Finset

/-- One inertia element on a flag of smooth sections. The index j is
the dimension of the section, i the cohomological degree. Use either
ordinary inertia away from the coefficient or the finite inertial type. -/
structure Flag (D n : ℕ) where
  mult : ℕ → ℕ → Qbar →₀ ℕ
  alt : ℕ → Qbar →₀ ℤ
  signed : ∀ j ≤ n, ∀ x, alt j x =
    ∑ i ∈ range (2*j+1), (-1:ℤ)^i * (mult j i x : ℤ)
  betti : ∀ j ≤ n, (∑ i ∈ range (2*j+1), (mult j i).support.card) ≤ D
  ochiai : ∀ j ≤ n, Integral (alt j)
  finiteOrder : ∀ j ≤ n, ∀ i ≤ 2*j, ∀ x, mult j i x ≠ 0 → 0 < orderOf x
  weak : ∀ j < n, ∀ i < j+1, ∀ x, mult (j+1) i x ≠ 0 → mult j i x ≠ 0
  dual : ∀ j ≤ n, ∀ i ≤ 2*j, j < i → ∀ x, mult j i x ≠ 0 → mult j (2*j-i) x⁻¹ ≠ 0

namespace Flag
variable {D n : ℕ} (F : Flag D n)

theorem support {j : ℕ} (hj : j ≤ n) : (F.alt j).support.card ≤ D := by
  classical
  refine le_trans ?_ (F.betti j hj)
  refine le_trans (card_le_card ?_) (card_biUnion_le
    (s := range (2*j+1)) (t := fun i => (F.mult j i).support))
  intro x hx
  by_contra hn
  apply Finsupp.mem_support_iff.mp hx
  rw [F.signed j hj]
  apply sum_eq_zero
  intro i hi
  have hz : F.mult j i x = 0 := by
    by_contra he
    exact hn (mem_biUnion.mpr ⟨i,hi,Finsupp.mem_support_iff.mpr he⟩)
  rw [hz,Nat.cast_zero,mul_zero]

theorem survives {j : ℕ} (hj : j ≤ n) {x : Qbar} (hx : F.mult j j x ≠ 0)
    (h : ∀ i ≤ 2*j, i ≠ j → F.mult j i x = 0) : F.alt j x ≠ 0 := by
  rw [F.signed j hj,sum_eq_single_of_mem j (mem_range.mpr (by omega))]
  · exact mul_ne_zero (pow_ne_zero _ (by decide)) (by exact_mod_cast hx)
  · intro i hi hij
    rw [h i (Nat.le_of_lt_succ (mem_range.mp hi)) hij,Nat.cast_zero,mul_zero]

theorem bounded {j : ℕ} (hj : j ≤ n) :
    ∀ i ≤ 2*j, ∀ x, F.mult j i x ≠ 0 → (orderOf x).totient ≤ D := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have low (i : ℕ) (hi : i < j) (x : Qbar) (hx : F.mult j i x ≠ 0) :
        (orderOf x).totient ≤ D := by
      cases j with
      | zero => omega
      | succ k =>
        exact ih k (by omega) (by omega) i (by omega) x
          (F.weak k (by omega) i hi x hx)
    have off (i : ℕ) (hi : i ≤ 2*j) (hne : i ≠ j) (x : Qbar) (hx : F.mult j i x ≠ 0) :
        (orderOf x).totient ≤ D := by
      rcases lt_or_gt_of_ne hne with hl|hu
      · exact low i hl x hx
      · have h := low (2*j-i) (by omega) _ (F.dual j hj i hi hu x hx)
        have he : orderOf x⁻¹ = orderOf x := by simp [orderOf_eq_orderOf_iff,inv_pow]
        rwa [he] at h
    intro i hi x hx
    by_cases h : i ≠ j
    · exact off i hi h x hx
    have hEq := not_ne_iff.mp h
    subst i
    by_contra hd
    have hz : F.alt j x ≠ 0 := F.survives hj hx (fun k hk he => by
      by_contra h'
      exact hd (off k hk he x h'))
    exact hd ((orbit (F.ochiai j hj) hz (F.finiteOrder j hj j hi x hx)
      (IsPrimitiveRoot.orderOf _)).trans (F.support hj))

theorem killed (i : ℕ) (hi : i ≤ 2*n) (x : Qbar) (hx : F.mult n i x ≠ 0) :
    x^(2*D).factorial = 1 :=
  orderOf_dvd_iff_pow_eq_one.mp (exponent (F.finiteOrder n le_rfl i hi x hx)
    (F.bounded le_rfl i hi x hx))

end Flag

/-- Eigenvalues under tensor products, direct summands, subquotients
and duals. Passing to a subquotient only removes entries. -/
inductive Generated (D : ℕ) : Qbar → Prop
| unit : Generated D 1
| fibre {n i : ℕ} (F : Flag D n) (hi : i ≤ 2*n) {x} (hx : F.mult n i x ≠ 0) : Generated D x
| mul {x y} : Generated D x → Generated D y → Generated D (x*y)
| inv {x} : Generated D x → Generated D x⁻¹

theorem Generated.killed {D : ℕ} {x : Qbar} (h : Generated D x) :
    x^(2*D).factorial = 1 := by
  induction h with
  | unit => exact one_pow _
  | fibre F hi hx => exact F.killed _ hi _ hx
  | mul _ _ hx hy => rw [mul_pow,hx,hy,one_mul]
  | inv _ hx => rw [inv_pow,hx,inv_one]

end Adelic.Signed
