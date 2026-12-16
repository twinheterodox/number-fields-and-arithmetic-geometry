module

public import MixedDerivatives.Example
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

@[expose] public section
noncomputable section
namespace MixedDerivatives
open Finset

variable {K : Type*} [Field K] {ζ : K}

def periodSum (ζ : K) := ζ+ζ^2+ζ^4

theorem branch_divisor (h : IsPrimitiveRoot ζ 7) :
    let s := periodSum ζ
    ζ ≠ ζ^2 ∧ ζ ≠ ζ^4 ∧ ζ^2 ≠ ζ^4 ∧
    ζ^7 = 1 ∧ (ζ^2)^7 = 1 ∧ (ζ^4)^7 = 1 ∧
    s^2+s+2 = 0 ∧ (2*s+1)^2 = -7 ∧ periodSum (ζ^3) = -1-s ∧
    ∀ X : K, (X-ζ)*(X-ζ^2)*(X-ζ^4) = X^3-s*X^2+(-1-s)*X-1 := by
  have h7 := h.pow_eq_one
  have hg : 1 + ζ + ζ^2 + ζ^3 + ζ^4 + ζ^5 + ζ^6 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (h.ne_one (by decide)))
    linear_combination h7
  have hs : (periodSum ζ)^2+periodSum ζ+2=0 := by
    unfold periodSum
    linear_combination 2*hg+ζ*h7
  have hh : periodSum (ζ^3) = -1-periodSum ζ := by
    unfold periodSum
    linear_combination hg+ζ^5*h7
  refine ⟨?_,?_,?_,h7,?_,?_,hs,?_,hh,?_⟩
  · intro he
    exact absurd (h.pow_inj (by decide : 1 < 7) (by decide : 2 < 7) (by simpa using he)) (by decide)
  · intro he
    exact absurd (h.pow_inj (by decide : 1 < 7) (by decide : 4 < 7) (by simpa using he)) (by decide)
  · intro he
    exact absurd (h.pow_inj (by decide) (by decide) he) (by decide)
  · rw [← pow_mul,mul_comm,pow_mul,h7,one_pow]
  · rw [← pow_mul,mul_comm,pow_mul,h7,one_pow]
  · linear_combination 4*hs
  · intro X
    unfold periodSum
    linear_combination X*hg-h7

theorem branch_reduction {p : ℕ} [CharP K p] (hp : p.Prime) (hn : 7 < p)
    (he : p ≡ 2 [MOD 7] ∨ p ≡ 4 [MOD 7]) (h : IsPrimitiveRoot ζ 7) :
    periodSum ζ ∈ (⊥ : Subfield K) ∧ 2*periodSum ζ+1 ≠ 0 := by
  let : Fact p.Prime := ⟨hp⟩
  have h7 := h.pow_eq_one
  have hv : ζ^p = ζ^(p%7) := by
    calc
      _ = ζ^(p%7+7*(p/7)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add,pow_mul,h7,one_pow,mul_one]
  constructor
  · rw [Subfield.mem_bot_iff_pow_eq_self K p,← frobenius_def]
    unfold periodSum
    rw [map_add,map_add,map_pow,map_pow,frobenius_def,hv]
    rcases he with he|he
    · rw [show p%7=2 from he]
      linear_combination ζ*h7
    · rw [show p%7=4 from he]
      linear_combination (ζ^9+ζ^2+ζ)*h7
  · have hs := (branch_divisor h).2.2.2.2.2.2.2.1
    intro e
    rw [e,zero_pow (by decide : (2:ℕ) ≠ 0),eq_neg_iff_add_eq_zero,zero_add] at hs
    have hh : ((7:ℕ):K) ≠ 0 := by
      rw [ne_eq,CharP.cast_eq_zero_iff K p]
      exact Nat.not_dvd_of_pos_of_lt (by decide) hn
    exact hh (by simpa using hs)
end MixedDerivatives
