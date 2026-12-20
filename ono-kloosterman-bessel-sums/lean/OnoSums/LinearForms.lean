module

public import OnoSums.Normalized

@[expose] public section
noncomputable section
namespace OnoSums

open MvPolynomial
variable {I J : Type} [Fintype I] {x : I → ℂ} {y : J → ℂ}

/-- Linear forms in independent variables are algebraically independent
precisely when their values are linearly independent. -/
theorem forms_iff (h : AlgebraicIndependent A x)
    (hr : ∀ j, ∃ w : I → A, y j = row w x) :
    AlgebraicIndependent A y ↔ LinearIndependent A y := by
  classical
  refine ⟨fun ha => ha.linearIndependent,fun hl => ?_⟩
  choose w hw using hr
  let p : J → MvPolynomial I A := fun j => ∑ i, w j i • X i
  have he : (aeval x).comp (aeval p) = (aeval y : MvPolynomial J A →ₐ[A] ℂ) := by
    ext j : 1
    rw [AlgHom.comp_apply,aeval_X,aeval_X,hw]
    simp only [p,map_sum,map_smul,aeval_X]
    rfl
  let f := Finsupp.linearCombination A y
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (linearIndependent_iff_injective_finsuppLinearCombination.mp hl))
  let v : ℂ →ₗ[A] MvPolynomial J A := (Finsupp.linearCombination A X).comp g
  have hv (j : J) : v (y j) = X j := by
    have he' : f (Finsupp.single j 1) = y j := by simp [f]
    rw [← he']
    change Finsupp.linearCombination A X ((g.comp f) _) = _
    rw [hg]
    simp
  have hh : (aeval (v ∘ x)).comp (aeval p) = AlgHom.id A (MvPolynomial J A) := by
    ext j : 1
    rw [AlgHom.comp_apply,aeval_X,AlgHom.id_apply,← hv j,hw]
    simp only [p,map_sum,map_smul,aeval_X,Function.comp_apply]
    change _ = v (∑ i, w j i • x i)
    rw [map_sum]
    simp only [map_smul]
  rw [algebraicIndependent_iff_injective_aeval,← he]
  intro r s hcomp
  have hrs : aeval p r = aeval p s := h hcomp
  have he' := congrArg (aeval (v ∘ x)) hrs
  change ((aeval (v ∘ x)).comp (aeval p)) r = ((aeval (v ∘ x)).comp (aeval p)) s at he'
  rwa [hh] at he'

end OnoSums
