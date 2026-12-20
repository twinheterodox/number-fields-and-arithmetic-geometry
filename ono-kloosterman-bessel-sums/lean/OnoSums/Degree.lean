module

public import OnoSums.Sharing

@[expose] public section
noncomputable section
namespace OnoSums
open IntermediateField

variable {I J : Type} {x : I → ℂ} {y : J → ℂ}

def plusPi (x : I → ℂ) (o : Option I) : ℂ := o.elim tau x

theorem gen_option (x : I → ℂ) :
    gen (plusPi x) = withPi (gen x) := by
  apply eq_of_forall_ge_iff
  intro E
  rw [gen_le,withPi_le,gen_le]
  exact ⟨fun h => ⟨fun i => h (.some i),h none⟩,fun h o => by
    cases o with
    | some i => exact h.1 i
    | none => exact h.2⟩

theorem gen_sum (x : I → ℂ) (y : J → ℂ) :
    gen (Sum.elim x y) = gen x ⊔ gen y := by
  apply eq_of_forall_ge_iff
  intro E
  rw [gen_le,sup_le_iff,gen_le,gen_le]
  exact ⟨fun h => ⟨fun i => h (.inl i), fun j => h (.inr j)⟩,fun h o => by
    cases o with
    | inl i => exact h.1 i
    | inr j => exact h.2 j⟩

def internal (x : I → ℂ) (i : I) : gen x := ⟨x i,in_gen x i⟩

theorem generated (x : I → ℂ) :
    Algebra.IsAlgebraic (Algebra.adjoin A (Set.range (internal x))) (gen x) := by
  have ht : adjoin A (Set.range (internal x)) = ⊤ := by
    apply (gen x).lift_injective
    rw [lift_adjoin,lift_top,← Set.range_comp]
    rfl
  apply IntermediateField.isAlgebraic_adjoin_iff_top.mp
  refine ⟨fun z => ?_⟩
  exact isAlgebraic_algebraMap (⟨z,by rw [ht]; trivial⟩ : adjoin A (Set.range (internal x)))

theorem exact_degree [Fintype I] (h : AlgebraicIndependent A x) :
    Algebra.trdeg A (gen x) = (Fintype.card I : Cardinal) := by
  have hi : AlgebraicIndependent A (internal x) :=
    AlgebraicIndependent.of_comp (gen x).val h
  have hb := hi.isTranscendenceBasis_iff_isAlgebraic.mpr (generated x)
  simpa using hb.cardinalMk_eq_trdeg.symm

theorem full_degree [Fintype I] (h : (Fintype.card I : Cardinal) ≤ Algebra.trdeg A (gen x)) :
    AlgebraicIndependent A x := by
  let := generated x
  let : FaithfulSMul A (gen x) := (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap A (gen x)).injective
  have hb := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite A (internal x) (by simpa using h)
  exact hb.1.map' (f := (gen x).val) (fun _ _ e => Subtype.ext e)

theorem pi_independent (h : AlgebraicIndependent A x)
    (ht : Transcendental (gen x) tau) : AlgebraicIndependent A (plusPi x) :=
  (h.option_iff_transcendental tau).mpr (IntermediateField.transcendental_adjoin_iff.mp ht)

theorem over_pi (h : AlgebraicIndependent A (plusPi x)) : AlgebraicIndependent piField x := by
  let f : I ⊕ Unit → Option I := Sum.elim some (fun _ => none)
  have hi : Function.Injective f := by
    rintro (i|i) (j|j) he <;> simp_all [f]
  have he : AlgebraicIndependent A (Sum.elim x (fun _ : Unit => tau)) := by
    rw [show Sum.elim x (fun _ : Unit => tau) = plusPi x ∘ f by funext o; cases o <;> rfl]
    exact h.comp f hi
  have hb := (AlgebraicIndependent.sumElim_iff.mp he).2
  rw [Set.range_const] at hb
  exact IntermediateField.algebraicIndependent_adjoin_iff.mpr hb

end OnoSums
