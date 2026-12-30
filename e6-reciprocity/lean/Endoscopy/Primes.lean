module

public import Endoscopy.Nonvanishing
public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.Group

@[expose] public section
noncomputable section
namespace Endoscopy

abbrev GQ := AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ

/-- Image of the units of the real nonic field in the residue groups. -/
structure Arithmetic where
  inert : ℕ → Prop
  U : Type
  X : ℕ → Type
  [group : ∀ q, CommGroup (X q)]
  bar : ∀ q, U → X q

attribute [instance] Arithmetic.group

namespace Arithmetic
variable (a : Arithmetic)

def powers (q d : ℕ) : Prop := ∀ u, ∃ y : a.X q, a.bar q u = y^d

def base (q : ℕ) : Prop :=
  37 < q ∧ q.Prime ∧ a.inert q ∧ q % 3 = 2 ∧ q % 19 = 4

def good (q : ℕ) : Prop := a.base q ∧ q % 13 = 3 ∧ a.powers q 247

def usePrime (q l : ℕ) : Prop :=
  (l = 13 ∧ a.good q) ∨
    (l = 691 ∧ q = 4583 ∧ a.base q ∧ q % 691 = 437 ∧ a.powers q 19)

structure Examples where
  big : a.base 647429
  units : a.powers 647429 247
  small : a.base 4583
  partialUnits : a.powers 4583 19

structure Kummer where
  L : Type
  B : Type
  [gl : Group L]
  [gb : Group B]
  res : L →* B
  sigma : L
  cyc : orderOf (res sigma) = 18
  exp : ∀ x, res x = 1 → x^247 = 1
  frob : ℕ → L
  chebotarev : ∀ x, {q | frob q = x ∧ 37 < q ∧ Nat.Prime q}.Infinite
  cyclotomic : ∀ q, 37 < q → q.Prime → res (frob q) = res sigma →
    a.inert q ∧ q % 3 = 2 ∧ q % 19 = 4 ∧ q % 13 = 3
  norm : ∀ q, a.base q → frob q ^ 18 = 1 →
    ∀ u, ∃ y : a.X q, (a.bar q u)^2 = y^247

attribute [instance] Kummer.gl Kummer.gb

theorem infinite (k : a.Kummer) : {q | a.good q}.Infinite := by
  have h : k.res k.sigma ^ 18 = 1 := k.cyc ▸ pow_orderOf_eq_one _
  let x := k.sigma ^ 1729
  have hx : k.res x = k.res k.sigma := by
    rw [show x = k.sigma ^ (18 * 96 + 1) from rfl,map_pow,pow_succ,pow_mul,h,one_pow,one_mul]
  have he : x^18 = 1 := by
    have t := k.exp (k.sigma ^ 18) (by rw [map_pow,h])
    rw [show x = k.sigma ^ (247 * 7) from rfl,← pow_mul,
      show 247 * 7 * 18 = 18 * 247 * 7 from rfl,pow_mul,pow_mul,t,one_pow]
  apply (k.chebotarev x).mono
  rintro q ⟨hq,h37,hp⟩
  obtain ⟨i,u,v,w⟩ := k.cyclotomic q h37 hp (by rw [hq,hx])
  have b : a.base q := ⟨h37,hp,i,u,v⟩
  refine ⟨b,w,fun r => ?_⟩
  obtain ⟨y,hy⟩ := k.norm q b (by rw [hq,he]) r
  refine ⟨a.bar q r / y^123,?_⟩
  rw [div_pow,← pow_mul,mul_comm 123, pow_mul,← hy,← pow_mul,
    show 247 = 2*123+1 from rfl,pow_succ',mul_div_cancel_right]

theorem input {q l : ℕ} (h : a.usePrime q l) :
    a.base q ∧ a.powers q 19 ∧ Allowed (19*l) ∧ (l = 13 ∨ l = 691) := by
  rcases h with ⟨rfl,b,_,hp⟩|⟨rfl,_,b,_,hp⟩
  · refine ⟨b,fun u => ?_,Or.inl rfl,Or.inl rfl⟩
    obtain ⟨y,hy⟩ := hp u
    exact ⟨y^13,by rw [hy,← pow_mul]⟩
  · exact ⟨b,hp,Or.inr rfl,Or.inr rfl⟩

end Arithmetic
end Endoscopy
