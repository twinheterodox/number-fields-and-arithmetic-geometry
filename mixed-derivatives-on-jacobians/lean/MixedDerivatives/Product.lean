module

public import MixedDerivatives.Row
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

@[expose] public section
noncomputable section
namespace MixedDerivatives
open Finset


variable {g N : ℕ} {K : Type*} [CommRing K]

theorem weighted_remainder (x v : Fin g → K) (k : ℕ)
    (h : ∀ j < g, (∑ t, v t * x t^j) = if j = 0 then 1 else 0)
    (S : Finset (Fin g)) (hk : k + S.card ≤ g) :
    (∑ t, v t * x t^k * ∏ u ∈ S, (x t - x u)) =
      (if k + S.card = g then ∑ t, v t * x t^g else 0) +
      (if k = 0 ∧ 0 < g then ∏ u ∈ S, -x u else 0) := by
  induction S using Finset.induction_on generalizing k with
  | empty =>
    simp only [card_empty,add_zero] at hk
    simp only [prod_empty,mul_one,card_empty,add_zero]
    by_cases hkg : k = g
    · subst k
      rw [ite_eq_left rfl,ite_eq_right (by omega : ¬ (g = 0 ∧ 0 < g)), add_zero]
    rw [h k (by omega),ite_eq_right hkg, zero_add]
    have hg : 0 < g := by omega
    simp [hg]
  | @insert i S hmem ih =>
    rw [card_insert_of_notMem hmem] at hk
    have he (t : Fin g) : v t*x t^k * ∏ u ∈ insert i S, (x t - x u) =
        v t*x t^(k+1) * (∏ u ∈ S,(x t - x u)) -
        x i * (v t*x t^k * (∏ u ∈ S,(x t - x u))) := by
      rw [prod_insert hmem,pow_succ]
      ring
    rw [sum_congr rfl (fun t _ => he t),sum_sub_distrib,← mul_sum, ih (k+1) (by omega : k+1+S.card ≤ g),
      ih k (by omega),card_insert_of_notMem hmem,prod_insert hmem,
      ite_eq_right (by omega : k + S.card ≠ g), ite_eq_right (by omega : ¬ (k+1=0 ∧ 0 < g)),
      show k+1+S.card=k+(S.card+1) by omega]
    split_ifs <;> ring

theorem row_denominator {p j : ℕ} (hp : p.Prime) (hj : j ≤ p) :
    multiplicity p ((p*j).factorial * (p-j).factorial) =
      if j = 0 then 1 else if j = p then p+1 else j := by
  let : Fact p.Prime := ⟨hp⟩
  have h0 (n : ℕ) (hn : n < p) : multiplicity p n.factorial = 0 :=
    multiplicity_eq_zero_of_not_dvd ((hp.dvd_factorial).not.mpr (by omega))
  have h1 : multiplicity p p.factorial = 1 := by
    have e := multiplicity_factorial_mul (p := p) 1
    rw [Nat.mul_one,h0 _ hp.one_lt] at e
    exact e
  rw [Nat.multiplicity_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
    multiplicity_factorial_mul]
  split
  next hz =>
    subst j
    rw [Nat.sub_zero,h1,h0 _ hp.pos]
  next hz =>
    split
    next he =>
      subst j
      rw [h1,h0 _ (by have := hp.pos;omega)]
      omega
    next he =>
      rw [h0 _ (by omega), h0 _ (by omega)]
      omega

end MixedDerivatives
