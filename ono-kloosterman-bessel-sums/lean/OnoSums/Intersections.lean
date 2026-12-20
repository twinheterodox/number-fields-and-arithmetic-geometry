module

public import OnoSums.Degree

@[expose] public section
noncomputable section
namespace OnoSums

open IntermediateField MvPolynomial
variable {I J : Type} {x : I → ℂ} {y : J → ℂ}

/-- A rational expression in x which belongs to F(y) is constant.
Compare a coefficient at any nonzero term of the denominator. -/
theorem rational_intersection {F : Type} [Field F] [Algebra F ℂ]
    (h : AlgebraicIndependent F (Sum.elim x y)) {z : ℂ}
    (hx : z ∈ adjoin F (Set.range x)) (hy : z ∈ adjoin F (Set.range y)) :
    ∃ c : F, algebraMap F ℂ c = z := by
  classical
  let E := adjoin F (Set.range y)
  have hi : AlgebraicIndependent E x :=
    IntermediateField.algebraicIndependent_adjoin_iff.mpr
      (AlgebraicIndependent.sumElim_iff.mp h).2
  obtain ⟨r,s,he⟩ := (mem_adjoin_range_iff F x z).mp hx
  by_cases hz : aeval x s = 0
  · exact ⟨0,by rw [he,hz,div_zero,map_zero]⟩
  let a : E := ⟨z,hy⟩
  have hp : C a * MvPolynomial.map (algebraMap F E) s = MvPolynomial.map (algebraMap F E) r := by
    apply hi
    rw [map_mul,aeval_C,aeval_map_algebraMap,aeval_map_algebraMap]
    exact (eq_div_iff hz).mp he
  have hn : s ≠ 0 := fun e => hz (by rw [e,map_zero])
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr (support_eq_empty.not.mpr hn)
  have hs := mem_support_iff.mp hi
  have he' := congrArg (fun p : MvPolynomial I E => p.coeff i) hp
  rw [coeff_C_mul,coeff_map,coeff_map] at he'
  have ha : algebraMap F E (r.coeff i / s.coeff i) = a := by
    rw [map_div₀,← he',mul_div_cancel_right₀ _ ((map_ne_zero (algebraMap F E)).mpr hs)]
  refine ⟨r.coeff i / s.coeff i,?_⟩
  rw [IsScalarTower.algebraMap_apply F E ℂ,ha]
  rfl

theorem intersections (h : AlgebraicIndependent A (plusPi (Sum.elim x y))) :
    gen x ⊓ gen y = ⊥ ∧ withPi (gen x) ⊓ withPi (gen y) = piField := by
  have hi : AlgebraicIndependent A (Sum.elim x y) := (AlgebraicIndependent.option_iff.mp h).1
  constructor
  · apply le_bot_iff.mp
    intro z hz
    obtain ⟨c,rfl⟩ := rational_intersection hi hz.1 hz.2
    exact (⊥ : IntermediateField A ℂ).algebraMap_mem c
  · change (gen x ⊔ piField) ⊓ (gen y ⊔ piField) = piField
    apply le_antisymm _ (le_inf le_sup_right le_sup_right)
    rw [sup_comm _ piField,sup_comm (gen y),gen,gen,
      ← restrictScalars_adjoin_eq_sup,← restrictScalars_adjoin_eq_sup]
    intro z hz
    obtain ⟨c,rfl⟩ := rational_intersection (over_pi h) hz.1 hz.2
    exact c.prop

end OnoSums
