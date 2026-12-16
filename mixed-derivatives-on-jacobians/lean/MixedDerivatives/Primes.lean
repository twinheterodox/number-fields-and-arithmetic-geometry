module

public import MixedDerivatives.Branch
public import Mathlib.NumberTheory.LSeries.PrimesInAP

@[expose] public section
noncomputable section
namespace MixedDerivatives
open Finset


theorem doubling_primes (l b : ℕ) :
    ∃ p > max b (2^(l+2)-1), p.Prime ∧ p ≡ 2 [MOD 2^(l+2)-1] := by
  have h : 2 ≤ 2^(l+1) := Nat.le_self_pow (by omega) 2
  apply Nat.forall_exists_prime_gt_and_modEq
  · rw [pow_succ' 2 (l+1)]
    omega
  · apply Nat.coprime_two_left.mpr
    exact ⟨2^(l+1)-1, by rw [pow_succ' 2 (l+1)]; omega⟩

end MixedDerivatives
