module

public import Integrands.Consequences

@[expose] public section
noncomputable section
namespace Integrands
open Set IntermediateField Real
variable {s : Set ℂ} {x : Plane}

theorem column_independent (hx : x ≠ 0) (data : columnData x s) :
    AlgebraicIndependent (adjoin A s) x := by
  apply moves.independent
  intro b hb y hy
  obtain ⟨J,B,hxB,act,hr⟩ := data b hb
  obtain ⟨i,hi⟩ := survives J (by decide) (by simp)
  rw [Subsingleton.elim i 0] at hi
  obtain ⟨he,hf⟩ := act hi
  obtain ⟨H,hH,fix,hm⟩ := hr y (plane_orbit he hf hxB hx y (fun eq => hy 0 (congrFun eq 0)))
  exact ⟨H,hH,fun z hz => of_mem (fix z hz),hm⟩

theorem rescale (hb : brown x) (j : Index) :
    ∃ c : adjoin A s, c ≠ 0 ∧ scaled j = (c:ℂ) * x (side j) := by
  obtain ⟨c,hc,e⟩ := hb.scaled j
  exact ⟨algebraMap A (adjoin A s) c,(map_ne_zero (algebraMap A (adjoin A s))).mpr hc,e⟩

theorem pair_independent (h : AlgebraicIndependent (adjoin A s) x) (hb : brown x) :
    AlgebraicIndependent (FieldOf s) ![critical 10,(π:ℂ) * critical 9] := by
  have hi : AlgebraicIndependent (adjoin A s) ![scaled 10,scaled 9] := by
    apply scale_independent h
    intro i
    fin_cases i
    · exact rescale hb 10
    · exact rescale hb 9
  rw [show scaled 10 = critical 10 by
        unfold scaled; rw [show 10-(10:Index).val = 0 from rfl,pow_zero,one_mul],
      show scaled 9 = (π:ℂ) * critical 9 by
        unfold scaled; rw [show 10-(9:Index).val = 1 from rfl,pow_one]] at hi
  exact hi.algebraicClosure

theorem each_value (h : AlgebraicIndependent (adjoin A s) x) (hb : brown x)
    (C : Calculus) (inc : (R 11 : Set ℂ) ⊆ s) (entries : ∀ i, x i ∈ S 11) (j : Index) :
    Transcendental (FieldOf s) (scaled j) ∧ minimum S (scaled j) 11 ∧ minimum R (scaled j) 12 := by
  have hi : AlgebraicIndependent (adjoin A s) (fun _ : Unit => scaled j) :=
    scale_independent (h.comp (fun _ : Unit => side j) (fun _ _ _ => Subsingleton.elim _ _))
      (fun _ => rescale hb j)
  have tr : Transcendental (FieldOf s) (scaled j) := hi.algebraicClosure.transcendental ()
  obtain ⟨c,_,e⟩ := hb.scaled j
  have mem : scaled j ∈ S 11 := by
    unfold scaled
    rw [e]
    exact (S 11).smul_mem c (entries _)
  refine ⟨tr,exact_counts C mem (fun he => ?_)⟩
  exact hi.transcendental () (isAlgebraic_algebraMap (⟨scaled j,subset_adjoin A s (inc he)⟩ :
    adjoin A s))

end Integrands
