module

public import MixedDerivatives.Residue

@[expose] public section
noncomputable section
namespace MixedDerivatives
open Finset


namespace Jet
variable {p : ℕ}

theorem blocks (hp : p.Prime) (n : ℕ) :
    ∃ c : ℕ, (p*n+(p-1)).factorial = p^n * c ∧
      (c:ZMod p) = (-1:ZMod p)^(n+1) * n.factorial := by
  let : Fact p.Prime := ⟨hp⟩
  have hw := ZMod.wilsons_lemma p
  induction n with
  | zero => exact ⟨(p-1).factorial, by simp,by simp⟩
  | succ n ih =>
    obtain ⟨c,hc,hc'⟩ := ih
    refine ⟨(n+1)*c*(p*(n+1)+1).ascFactorial (p-1), ?_, ?_⟩
    · rw [← Nat.factorial_mul_ascFactorial,
        show p*(n+1) = (p*n+(p-1))+1 from by rw [Nat.mul_succ]; have := hp.pos; omega,
        Nat.factorial_succ,hc,pow_succ]
      rw [show p*n+(p-1)+1 = p*(n+1) from by rw [Nat.mul_succ];have := hp.pos;omega]
      ring
    · rw [Nat.cast_mul,Nat.cast_mul,Arc.asc,hc',hw,Nat.factorial_succ,Nat.cast_mul,
        pow_succ _ (n+1)]
      ring

theorem final_block (hp : p.Prime) (ho : Odd p) :
    ∃ c : ℕ, (p^2-1).factorial = p^(p-1)*c ∧ (c:ZMod p) = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨c,hc,he⟩ := blocks hp (p-1)
  rw [Nat.sub_add_cancel hp.pos,ho.neg_one_pow,ZMod.wilsons_lemma p,neg_mul_neg,one_mul] at he
  have hh : p*(p-1)+(p-1) = p^2-1 := by
    rw [Nat.mul_sub,mul_one,sq]
    have := Nat.le_mul_of_pos_right p hp.pos
    have := hp.pos
    omega
  rw [hh] at hc
  exact ⟨c,hc,he⟩
end Jet

end MixedDerivatives
