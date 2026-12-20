module

public import OnoSums.Intersections

@[expose] public section
noncomputable section
namespace OnoSums

open IntermediateField

def pureDegree (E : IntermediateField A ℂ) (d : ℕ) : Prop :=
  Algebra.trdeg A E = (d : Cardinal) ∧
    ∃ x : Fin d → ℂ, AlgebraicIndependent A x ∧ gen x = E

theorem pure_gen {I : Type} [Fintype I] {x : I → ℂ}
    (h : AlgebraicIndependent A x) {d : ℕ} (hd : Fintype.card I = d) :
    pureDegree (gen x) d := by
  subst d
  let e := (Fintype.equivFin I).symm
  refine ⟨exact_degree h,x ∘ e,h.comp e e.injective,?_⟩
  rw [gen,gen,Set.range_comp,e.surjective.range_eq,Set.image_univ]

structure FieldTable (P M J I : IntermediateField A ℂ) (u h : ℕ) : Prop where
  positive : pureDegree P (u + h)
  negative : pureDegree M u
  both : pureDegree (P ⊔ M) (2*u + h)
  ordinary : pureDegree J (u + h + 1)
  modified : pureDegree I (u + 1)
  combined : pureDegree (J ⊔ I) (2*u + h + 1)
  coefficients : P ⊓ M = ⊥
  ordinaryEq : J = withPi P
  modifiedEq : I = withPi M
  common : J ⊓ I = piField

variable {U H : Type} [Fintype U] [Fintype H]
    {x : U ⊕ H → ℂ} {y : U → ℂ}

theorem counts (h : AlgebraicIndependent A (plusPi (Sum.elim x y))) :
    FieldTable (gen x) (gen y) (withPi (gen x)) (withPi (gen y))
      (Fintype.card U) (Fintype.card H) := by
  have hi : AlgebraicIndependent A (Sum.elim x y) := (AlgebraicIndependent.option_iff.mp h).1
  have hj : AlgebraicIndependent A (plusPi x) := by
    let f : Option (U ⊕ H) → Option ((U ⊕ H) ⊕ U) := Option.map Sum.inl
    have he : plusPi x = plusPi (Sum.elim x y) ∘ f := by funext o; cases o <;> rfl
    rw [he]
    exact h.comp f (Option.map_injective Sum.inl_injective)
  have hk : AlgebraicIndependent A (plusPi y) := by
    let f : Option U → Option ((U ⊕ H) ⊕ U) := Option.map Sum.inr
    have he : plusPi y = plusPi (Sum.elim x y) ∘ f := by funext o; cases o <;> rfl
    rw [he]
    exact h.comp f (Option.map_injective Sum.inr_injective)
  have he : withPi (gen x) ⊔ withPi (gen y) = withPi (gen x ⊔ gen y) := by
    unfold withPi
    simp only [sup_assoc,sup_left_comm,sup_comm,sup_idem]
  obtain ⟨hp,hb⟩ := intersections h
  refine ⟨pure_gen (AlgebraicIndependent.option_iff.mp hj).1 (by simp),
    pure_gen (AlgebraicIndependent.option_iff.mp hk).1 rfl,?_,?_,?_,?_,hp,rfl,rfl,hb⟩
  · rw [← gen_sum]
    exact pure_gen hi (by simp; omega)
  · rw [← gen_option]
    exact pure_gen hj (by simp)
  · rw [← gen_option]
    exact pure_gen hk (by simp)
  · rw [he,← gen_sum,← gen_option]
    exact pure_gen h (by simp; omega)

end OnoSums
