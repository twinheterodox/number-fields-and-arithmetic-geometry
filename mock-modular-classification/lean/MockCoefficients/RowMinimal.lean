module

public import MockCoefficients.RowRelation
public import MockCoefficients.RowDivide

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Monodromy
open Polynomial Finset Function
open scoped Classical

variable {Ω : Set (Row × ℂ)} {p q : Row → ℂ[X]} {n : ℕ}

def LeastStep (Ω : Set (Row × ℂ)) (n : ℕ) :=
  ∀ p, Relation Ω n p → ∀ v, p v = 0

def DenseRows (Ω : Set (Row × ℂ)) :=
  ∀ f, Regular f → (∀ v s, (v,s) ∈ Ω → f v = 0) → ∀ v, f v = 0

theorem Relation.drop (hp : Relation Ω (n+1) p) (h : ∀ v, (p v).coeff (n+1) = 0) :
    Relation Ω n p := by
  refine ⟨fun v => natDegree_le_iff_coeff_eq_zero.mpr ?_,hp.2⟩
  intro i hi
  rcases (Nat.succ_le_of_lt hi).eq_or_lt with e|e
  · rw [← e,h]
  exact coeff_eq_zero_of_natDegree_lt ((hp.1 v).trans_lt e)

theorem DenseRows.base (h : DenseRows Ω) : LeastStep Ω 0 := by
  intro p hp
  have hz := h _ (hp.2.1 0) (by
    intro v s hv
    have he := hp.2.2 v s hv
    rwa [eq_C_of_natDegree_le_zero (hp.1 v),eval_C] at he)
  intro v
  rw [eq_C_of_natDegree_le_zero (hp.1 v),hz,map_zero]

theorem first_relation (hd : DenseRows Ω) (h : ¬ LeastStep Ω n) :
    ∃ m, LeastStep Ω m ∧ ∃ f ∈ leads Ω (m+1), ∃ v, f v ≠ 0 := by
  induction n with
  | zero => exact (h hd.base).elim
  | succ n ih =>
    by_cases hl : LeastStep Ω n
    · unfold LeastStep at h
      push Not at h
      obtain ⟨p,hp,v,hv⟩ := h
      refine ⟨n,hl,(fun w => (p w).coeff (n+1)),⟨p,hp,fun _ => rfl⟩,?_⟩
      by_contra! he
      exact hv (hl p (hp.drop he) v)
    exact ih hl

theorem LeastStep.cross (hl : LeastStep Ω n) (hp : Relation Ω (n+1) p)
    (hq : Relation Ω (n+1) q) (v : Row) :
    (q v).coeff (n+1) * (p v).coeff n = (p v).coeff (n+1) * (q v).coeff n := by
  have hs := (hp.scale (hq.2.1 (n+1))).add (hq.scale (hp.2.1 (n+1)).neg)
  have he := hl _ (hs.drop (by
    intro w
    rw [coeff_add,coeff_C_mul,coeff_C_mul]
    ring)) v
  have e := congrArg (fun b : ℂ[X] => b.coeff n) he
  simp only [coeff_add,coeff_C_mul,neg_mul,coeff_zero,← sub_eq_add_neg,sub_eq_zero] at e
  exact e

end Monodromy
end MockCoefficients
