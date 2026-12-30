module

public import Endoscopy.Symbol

@[expose] public section
noncomputable section
namespace Endoscopy
open Finset

/-- One distinguished prime ideal per orbit. Offsets are the
prescribed symbols of unit multiples of the other generators. -/
structure Orbits (q l : ℕ) (F : Finset ℕ) (split : ℕ → Prop) where
  b : Symbols l
  x : ℕ → b.X
  residueSymbol : ℕ → (b.X →+ ZMod l) → Prop
  short : ℕ → Bool
  offset : ℕ → Fin 9 → ZMod l

def signal {l : ℕ} (s : Bool) (i : Fin 9) : ZMod l :=
  if i.val = 0 ∨ (s ∧ (i.val = 3 ∨ i.val = 6)) then 1 else 0

namespace Orbits
variable {q l : ℕ} {F : Finset ℕ} {split : ℕ → Prop}
variable (o : Orbits q l F split)

/-- A point in the Kummer family. The two CRT comparisons are on
single residue coordinates with all others trivial. -/
structure Point where
  s : ℕ
  large : 37 < s
  prime : s.Prime
  avoid : s ∉ F
  diff : s ≠ q
  mod3 : s % 3 = 2
  cyclo : s % l = 1
  symbol : o.b.X →+ ZMod l
  residue : o.residueSymbol s symbol
  inertiaQ : ZMod l → o.b.X
  atQ : ∀ a, o.b.L (inertiaQ a) = a ∧ ∀ i : Fin 9, symbol (o.b.σ^[i.val] (inertiaQ a)) = 0
  inertiaS : Fin 9 → ZMod l → o.b.X
  atS : ∀ i a, o.b.L (inertiaS i a) = 0 ∧ ∀ j : Fin 9,
    symbol (o.b.σ^[j.val] (inertiaS i a)) = if j = i then a else 0

variable [Fact l.Prime]

/-- Restrictions from the compositum over K(μₗ). The Kummer
pairing supplies values on units and free generators. The other
restriction concerns the fixed field and the cube roots of unity. -/
structure Extension (splits : ℕ → Prop) where
  G : Type
  A : Type
  B : Type
  [gg : Group G]
  [ga : Group A]
  [gb : Group B]
  kum : G →* A
  aux : G →* B
  exponent : ∀ x, x^l = (1 : A)
  degree : ∀ x, x^38 = (1 : B)
  sign : G
  involution : (aux sign)^2 = 1
  eval : A → o.b.X → ZMod l
  independent : ∀ t : ℕ → ZMod l, ∃ x,
    (∀ u, o.b.unit u → eval (kum x) u = -o.b.L u / 9) ∧
    ∀ p ∈ F, split p → ∀ i : Fin 9,
      eval (kum x) (o.b.σ^[i.val] (o.x p)) = o.offset p i + signal (o.short p) i * t p
  chebotarev : ∀ g, aux g = aux sign → ∃ z : o.Point, splits z.s ∧
    (∀ u, o.b.unit u → z.symbol u = eval (kum g) u) ∧
    ∀ p ∈ F, split p → ∀ i : Fin 9,
      z.symbol (o.b.σ^[i.val] (o.x p)) = eval (kum g) (o.b.σ^[i.val] (o.x p))

attribute [instance] Extension.gg Extension.ga Extension.gb

theorem prescribe {splits : ℕ → Prop} (k : o.Extension splits)
    (hl : Allowed (19*l)) (t : ℕ → ZMod l) :
    ∃ z : o.Point, splits z.s ∧
    (∀ x, o.b.unit x → z.symbol x = -o.b.L x / 9) ∧
    ∀ p ∈ F, split p → ∀ i : Fin 9,
      z.symbol (o.b.σ^[i.val] (o.x p)) = o.offset p i + signal (o.short p) i * t p := by
  obtain ⟨x,hx,ht⟩ := k.independent t
  have e : ∃ n m d : ℕ, 38*n = l*m+1 ∧ l = 2*d+1 := by
    unfold Allowed at hl
    rcases hl with h|h
    · exact ⟨12,35,6,by omega,by omega⟩
    · exact ⟨491,27,345,by omega,by omega⟩
  obtain ⟨n,m,d,hn,hd⟩ := e
  let g := x^(38*n) * k.sign^l
  have a : k.kum g = k.kum x := by
    simp only [g,map_mul,map_pow,k.exponent,hn,pow_succ,pow_mul,one_pow,one_mul,mul_one]
  have b : k.aux g = k.aux k.sign := by
    simp only [g,map_mul,map_pow,pow_mul,k.degree,one_pow,one_mul]
    rw [congrArg (fun i : ℕ => k.aux k.sign ^ i) hd,pow_succ,pow_mul,k.involution,one_pow,one_mul]
  obtain ⟨z,hz,hu,hp⟩ := k.chebotarev g b
  rw [a] at hu hp
  exact ⟨z,hz,fun u h => (hu u h).trans (hx u h),
    fun p h e i => (hp p h e i).trans (ht p h e i)⟩

def Suitable (z : o.Point) : Prop :=
  let c := o.b.character z.symbol
  (∀ x, o.b.unit x → c x = 0) ∧ (∀ x, c (o.b.σ x) = o.b.h * c x) ∧
  (∀ a, -c (z.inertiaQ a) = -a) ∧
  (∀ i, Function.Surjective fun a => c (z.inertiaS i a)) ∧
  (∀ p ∈ F, split p → ∀ j : ℕ, c (o.b.σ^[j] (o.x p)) ≠ 0)

theorem coeff (s : Bool) : o.b.mix (signal s) ≠ 0 := by
  have e : (o.b.h⁻¹)^3 = 1 := by rw [inv_pow,o.b.order,inv_one]
  have e6 : (o.b.h⁻¹)^6 = 1 := by rw [show (6:ℕ)=3*2 from rfl,pow_mul,e,one_pow]
  have h : (3:ZMod l) ≠ 0 := by
    intro z
    apply o.b.nine
    rw [show (9:ZMod l) = 3*3 by norm_num,z,zero_mul]
  rw [inv_pow] at e e6
  cases s <;> norm_num [Symbols.mix,Fin.sum_univ_succ,signal,e,e6]; exact h

theorem vary {splits : ℕ → Prop} (k : o.Extension splits)
    (hl : Allowed (19*l)) : ∃ z : o.Point, splits z.s ∧ o.Suitable z := by
  classical
  let base (p) := o.b.L (o.x p) + o.b.mix (o.offset p)
  let t (p) : ZMod l := if base p = 0 then 1 else 0
  obtain ⟨z,hsplit,hu,hz⟩ := o.prescribe k hl t
  let c := o.b.character z.symbol
  refine ⟨z,hsplit,o.b.cancel z.symbol hu,o.b.rotate z.symbol,fun a => ?_,fun i a => ?_,?_⟩
  · simp [Symbols.character,Symbols.mix,(z.atQ a).1,(z.atQ a).2]
  · refine ⟨a / (o.b.h⁻¹)^i.val,?_⟩
    simp [Symbols.character,Symbols.mix,(z.atS i _).1,(z.atS i _).2,
      mul_comm a,inv_mul_cancel_left₀ (pow_ne_zero _ o.b.hne)]
  · intro p hp hs j
    induction j with
    | zero =>
      have eq : c (o.x p) = base p + o.b.mix (signal (o.short p)) * t p := by
        simp only [c,Symbols.character,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Symbols.mix,hz p hp hs,
          mul_add,sum_add_distrib,base,sum_mul,mul_assoc,add_assoc]
      change c (o.x p) ≠ 0
      rw [eq]
      by_cases d : base p = 0
      · simpa [t,d] using o.coeff (o.short p)
      · simp [t,d]
    | succ j ih =>
      rw [Function.iterate_succ_apply',o.b.rotate]
      exact mul_ne_zero o.b.hne ih

end Orbits
end Endoscopy
