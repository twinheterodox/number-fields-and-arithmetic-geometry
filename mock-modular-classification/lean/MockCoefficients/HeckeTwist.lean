module

public import MockCoefficients.Oldforms

@[expose] public section
noncomputable section
namespace MockCoefficients
open Finset Function


namespace Density

variable {S : Finset ℕ} {a b : ArithmeticFunction ℂ} {p : ℕ}
    {X Y : ℕ → ℂ} {χ : ℕ →* ℂ}

/-- The local recurrence at a good prime, with X p the nebentypus
times the appropriate power of p. -/
def HeckeAt (a : ArithmeticFunction ℂ) (X : ℕ → ℂ) (p : ℕ) : Prop :=
  ∀ k : ℕ, a (p^(k+2)) = a p * a (p^(k+1)) - X p * a (p^k)

theorem twist_pow (ha : a.IsMultiplicative) (hb : b.IsMultiplicative)
    (h₁ : HeckeAt a X p) (h₂ : HeckeAt b Y p)
    (he : a p = χ p * b p) (hχ : X p = χ p ^ 2 * Y p) (k : ℕ) :
    a (p^k) = χ (p^k) * b (p^k) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [ha.map_one,hb.map_one]
  | one => simpa using he
  | more k h h' =>
    rw [h₁ k,h₂ k,h,h',he,hχ,map_pow χ,map_pow χ,map_pow χ,
      pow_add (χ p) k 2,pow_succ (χ p) k]
    ring

/-- A prime comparison suffices at every integer supported away from S,
including those with repeated factors. -/
theorem twist_of_primes (ha : a.IsMultiplicative) (hb : b.IsMultiplicative)
    (h : ∀ p : ℕ, Nat.Prime p → p ∉ S →
      HeckeAt a X p ∧ HeckeAt b Y p ∧ a p = χ p * b p ∧ X p = χ p ^ 2 * Y p)
    (m : ℕ) (hm : 0 < m) (hs : away S m) : a m = χ m * b m := by
  have hc : χ m = ∏ p ∈ m.primeFactors, χ (p^m.factorization p) :=
    (congrArg χ (Nat.prod_primeFactors_pow_factorization hm.ne')).trans (map_prod ..)
  rw [ha.multiplicative_factorization _ hm.ne',hb.multiplicative_factorization _ hm.ne',
    Finsupp.prod,Finsupp.prod,hc,Nat.support_factorization,← prod_mul_distrib]
  refine prod_congr rfl fun p hp => ?_
  obtain ⟨h₁,h₂,he,hχ⟩ := h p (Nat.prime_of_mem_primeFactors hp)
    (fun e => hs p e (Nat.dvd_of_mem_primeFactors hp))
  exact twist_pow ha hb h₁ h₂ he hχ _

end Density

end MockCoefficients
