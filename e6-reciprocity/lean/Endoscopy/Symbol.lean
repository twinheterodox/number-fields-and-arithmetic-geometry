module

public import Endoscopy.Image
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace Endoscopy
open Finset

/-- X is the group of generators in additive notation, with σ
the arithmetic Frobenius on the nonic field. -/
structure Symbols (l : ℕ) where
  X : Type
  [gx : AddCommGroup X]
  σ : X →+ X
  cycle : ∀ x, σ^[9] x = x
  unit : X → Prop
  invariant : ∀ x, unit x → unit (σ x)
  h : ZMod l
  order : h^3 = 1
  large : 7 < l
  L : X →+ ZMod l
  eig : ∀ x, L (σ x) = h * L x

attribute [instance] Symbols.gx

namespace Symbols
variable {l : ℕ} [Fact l.Prime] (b : Symbols l)

theorem hne : b.h ≠ 0 := by
  have := b.order
  intro eq
  rw [eq,zero_pow (by decide)] at this
  exact zero_ne_one this

include b in
theorem nine : (9 : ZMod l) ≠ 0 := by
  have h : (3 : ZMod l) ≠ 0 := by
    have e : (3 : ℕ) % l = 3 := Nat.mod_eq_of_lt (by have := b.large; omega)
    intro z
    have t := congrArg ZMod.val z
    rw [show (3 : ZMod l) = ((3:ℕ) : ZMod l) from rfl,ZMod.val_natCast,ZMod.val_zero,e] at t
    contradiction
  exact (show (9:ZMod l) = 3*3 by norm_num) ▸ mul_ne_zero h h

def mix (v : Fin 9 → ZMod l) : ZMod l := ∑ i, (b.h⁻¹)^i.val * v i

def character (s : b.X →+ ZMod l) : b.X →+ ZMod l where
  toFun x := b.L x + b.mix (fun i => s (b.σ^[i.val] x))
  map_zero' := by simp [mix]
  map_add' x y := by
    have hi (n : ℕ) : b.σ^[n] (x+y) = b.σ^[n] x + b.σ^[n] y := by
      induction n with
      | zero => rfl
      | succ n ih => simp only [Function.iterate_succ_apply',ih,map_add]
    simp only [map_add,mix,hi,mul_add,sum_add_distrib]
    exact add_add_add_comm _ _ _ _

theorem rotate (s : b.X →+ ZMod l) (x : b.X) :
    b.character s (b.σ x) = b.h * b.character s x := by
  have hn : (b.h⁻¹)^9 = 1 := by rw [inv_pow,show (9:ℕ) = 3*3 from rfl,pow_mul,b.order,one_pow,inv_one]
  have e (i : Fin 9) :
      b.h * ((b.h⁻¹)^(i+1 : Fin 9).val * s (b.σ^[(i+1 : Fin 9).val] x)) =
        (b.h⁻¹)^i.val * s (b.σ^[i.val] (b.σ x)) := by
    have r : b.h * (b.h⁻¹)^(i.val+1) = (b.h⁻¹)^i.val := by
      rw [pow_succ',← mul_assoc,mul_inv_cancel₀ b.hne,one_mul]
    rw [← mul_assoc,← Function.iterate_succ_apply]
    by_cases h : i.val = 8
    · have hi : (i+1 : Fin 9).val = 0 := by omega
      rw [hi,← r,h,b.cycle x,hn,pow_zero,Function.iterate_zero_apply]
    · rw [show (i+1 : Fin 9).val = i.val+1 by omega,r]
  simp only [character,AddMonoidHom.coe_mk,ZeroHom.coe_mk,b.eig,mix,mul_add,mul_sum]
  congr 1
  rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin 9))
    (fun i => b.h * ((b.h⁻¹)^i.val * s (b.σ^[i.val] x)))]
  exact sum_congr rfl fun i _ => (e i).symm

theorem cancel (s : b.X →+ ZMod l)
    (prescribed : ∀ x, b.unit x → s x = - b.L x / 9) (x : b.X) (hx : b.unit x) :
    b.character s x = 0 := by
  have he (i : ℕ) : b.unit (b.σ^[i] x) ∧ b.L (b.σ^[i] x) = b.h^i * b.L x := by
    induction i with
    | zero => simpa using hx
    | succ i ih =>
      rw [Function.iterate_succ_apply',b.eig,ih.2,pow_succ',mul_assoc]
      exact ⟨b.invariant _ ih.1,rfl⟩
  have d (i : Fin 9) : (b.h⁻¹)^i.val * s (b.σ^[i.val] x) = -b.L x/9 := by
    rw [prescribed _ (he _).1,(he _).2,inv_pow,mul_div_assoc',mul_neg,
      inv_mul_cancel_left₀ (pow_ne_zero _ b.hne)]
  change b.L x + (∑ i : Fin 9, (b.h⁻¹)^i.val * s (b.σ^[i.val] x)) = 0
  simp only [d,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  rw [mul_div_cancel₀ _ b.nine,add_neg_cancel]

end Symbols
end Endoscopy
