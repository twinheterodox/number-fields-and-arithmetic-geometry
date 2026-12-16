module

public import MixedDerivatives.RowLaw

@[expose] public section
noncomputable section
namespace MixedDerivatives
open Finset

open Jet
variable {R K : Type} [CommRing R] [Field K] {p N l g : ℕ}
    {r : Reduction R K p} {x z : Fin g → R} {s : ℕ → ℕ} {F : Fields R}

variable [CharP K p]
open scoped IsMulCommutative

variable {O L : Type} [CommRing O] [Field L] [CharP L p]
    [IsDomain R] [CharZero R] [Field.FG K]

omit [CharP L p] in
theorem Model.translate (m : Model N 1 r x z s F) (t : Mark p F O) (q : Reduction O L p)
    (f : R) (hf : f ∈ t.regular) (a b j : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (he : r.map (mixedAt F a b f) = -(rowScale p N s j : K)) (k u : ℕ) :
    ∃ y : O, t.atPoint (mixedAt F (a+k*(p^3-1)) (b+u*(p^3-1)) f) =
      (p:O)^(k*p+u*p^2)*y ∧
      q.map y = -(rowScale p N s j:L)*(rowStep p N s:L)^(k+u) := by
  let n := fun i : ℕ => if i = 0 then a else b
  let w := fun i : ℕ => if i = 0 then k else u
  have hn : ∀ i ∈ range 2, 2 ≤ n i := by intro i _; unfold n; split <;> assumption
  obtain ⟨y,hy,hy'⟩ := normalized p 1 F.op _ m.prime m.short_rule m.last_rule _
    m.long_rule (range 2) (fun i hi => Nat.le_of_lt_succ (mem_range.mp hi)) n w hn
    (F.act f) r.map
  simp only [orders,cost,shifts,multiplier,prod_range_succ,sum_range_succ,
    prod_range_zero,sum_range_zero,n,w,↓reduceIte,zero_add,one_mul,one_ne_zero,
    pow_one,map_mul,map_natCast,F.act_mul,F.act_pow] at hy hy'
  have hh : r.map y = r.map (-(rowScale p N s j:R)*(rowStep p N s:R)^(k+u)) := by
    unfold mixedAt at he
    rw [hy',he,map_mul,map_neg,map_natCast,map_pow,map_natCast,rowStep,Nat.cast_mul]
  have h₁ := natCast_mem t.regular (rowScale p N s j)
  have h₂ := natCast_mem t.regular (rowStep p N s)
  have h₃ := t.regular.neg_mem h₁
  have h₄ := t.regular.pow_mem h₂ (k+u)
  obtain ⟨v,hv,hv'⟩ := t.descend_value r q (t.iter_mem 0 _ (t.iter_mem 1 _ hf))
    (t.regular.mul_mem h₃ h₄) hy hh
  refine ⟨v,hv,?_⟩
  rw [hv',t.at_mul h₃ h₄,t.at_neg h₁,t.at_pow h₂,t.at_nat,t.at_nat,
    map_mul,map_neg,map_pow,map_natCast,map_natCast]

omit [CharP L p] in
theorem Model.first_lattice (m : Model N 1 r x z s F) (t : Mark p F O) (q : Reduction O L p)
    (hf : component F x z (s 2) 1 ∈ t.regular)
    (j k u : ℕ) (hj : 1 ≤ j) (hj' : j+3 ≤ p) :
    ∃ y : O, t.atPoint (mixedAt F (p*j+k*(p^3-1)) (p-1-j+u*(p^3-1))
        (component F x z (s 2) 1)) = (p:O)^(k*p+u*p^2)*y ∧
      q.map y = -(rowScale p N s j:L)*(rowStep p N s:L)^(k+u) :=
  m.translate t q _ hf _ _ j (m.prime.two_le.trans (Nat.le_mul_of_pos_right p hj))
    (by omega) (m.row_law j (by omega)).1 k u

omit [CharP L p] in
theorem Model.primitive_lattice (m : Model N 1 r x z s F) (t : Mark p F O)
    (q : Reduction O L p) (hg : component F x z (s 2) 0 ∈ t.regular)
    (j k u : ℕ) (hj : 1 ≤ j) (hj' : j+2 ≤ p) :
    ∃ y : O, t.atPoint (mixedAt F (p*j-1+k*(p^3-1)) (p-j+u*(p^3-1))
        (component F x z (s 2) 0)) = (p:O)^(k*p+u*p^2)*y ∧
      q.map y = -(rowScale p N s j:L)*(rowStep p N s:L)^(k+u) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  rw [Nat.mul_succ,show p-i.succ=p-1-i by omega]
  exact m.translate t q _ hg _ _ (i+1) (by omega) (by omega) (m.row_law i (by omega)).2 k u
end MixedDerivatives
