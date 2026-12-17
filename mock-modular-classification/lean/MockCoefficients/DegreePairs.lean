module

public import MockCoefficients.Rank
public import OAI.NumberTheory.Transcendence.Fields.Core

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Period
open IntermediateField Cardinal
variable {K E : IntermediateField ℚ ℂ} {ι : Type}

variable {I J D : Type} {a : I → ℂ} {b : J → ℂ} {x : D → ℂ}

theorem rel_generated : K.relDegree (generated K a) =
    Algebra.trdeg K (adjoin K (Set.range a)) := by
  rw [generated,← adjoinSet_eq,relDegree_adjoinSet]

theorem rel_bound : K.relDegree (generated K a) ≤ #I := by
  rw [generated,← adjoinSet_eq]
  exact relDegree_adjoinSet_le ..

theorem rel_independent [Finite I] (h : #I ≤ K.relDegree (generated K a)) :
    AlgebraicIndependent K a := by
  rw [generated,← adjoinSet_eq] at h
  exact ai_of_le_relDegree h

theorem independent_pair [Finite I] [Finite J]
    (hd : #I + #J ≤ Algebra.trdeg K (adjoin K (Set.range x)))
    (he : generated K x ≤ generated (generated K a) b) :
    AlgebraicIndependent K a ∧ AlgebraicIndependent (generated K a) b := by
  rw [← rel_generated] at hd
  have h := hd.trans (relDegree_mono he)
  rw [← relDegree_tower (show K ≤ generated K a from le_sup_left)
    (show generated K a ≤ generated (generated K a) b from le_sup_left)] at h
  constructor
  · apply rel_independent
    apply (add_le_add_iff_of_lt_aleph0 (mk_lt_aleph0_iff.mpr (inferInstance : Finite J))).mp
    exact h.trans (add_le_add le_rfl rel_bound)
  · apply rel_independent
    apply (add_le_add_iff_of_lt_aleph0 (mk_lt_aleph0_iff.mpr (inferInstance : Finite I))).mp
    rw [add_comm,add_comm _ (#I)]
    exact h.trans (add_le_add rel_bound le_rfl)

end Period
end MockCoefficients
