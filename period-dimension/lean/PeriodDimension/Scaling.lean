module

public import PeriodDimension.Curves

@[expose] public section
noncomputable section
namespace PeriodDimension
open MvPolynomial

variable {K : IntermediateField A ℂ} {I : Type} {x y : I → ℂ}

theorem scale_independent (h : AlgebraicIndependent K x)
    (hs : ∀ i, ∃ c : K, c ≠ 0 ∧ y i = (c : ℂ) * x i) :
    AlgebraicIndependent K y := by
  choose c hc he using hs
  let f : I → MvPolynomial I K := fun i => C (c i) * X i
  let g : I → MvPolynomial I K := fun i => C ((c i)⁻¹) * X i
  have e : (aeval x).comp (aeval f) = (aeval y : MvPolynomial I K →ₐ[K] ℂ) := by
    ext i
    simp [f,he,IntermediateField.algebraMap_apply]
  have ef : (aeval g).comp (aeval f) = AlgHom.id K (MvPolynomial I K) := by
    ext i : 1
    change aeval g (aeval f (X i)) = X i
    rw [aeval_X,show f i = C (c i) * X i from rfl,map_mul,aeval_C,aeval_X]
    change C (c i) * (C ((c i)⁻¹) * X i) = X i
    rw [← mul_assoc,← map_mul,mul_inv_cancel₀ (hc i),map_one,one_mul]
  rw [algebraicIndependent_iff_injective_aeval,← e]
  exact (algebraicIndependent_iff_injective_aeval.mp h).comp
    (Function.LeftInverse.injective (show Function.LeftInverse (aeval g) (aeval f) from
      fun p => DFunLike.congr_fun ef p))

theorem scale_iff (hs : ∀ i, ∃ c : K, c ≠ 0 ∧ y i = (c : ℂ) * x i) :
    AlgebraicIndependent K y ↔ AlgebraicIndependent K x := by
  refine ⟨fun h => scale_independent h ?_,fun h => scale_independent h hs⟩
  intro i
  obtain ⟨c,hc,he⟩ := hs i
  have hn : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  exact ⟨c⁻¹,inv_ne_zero hc,by rw [he,IntermediateField.coe_inv,inv_mul_cancel_left₀ hn]⟩

theorem indexed_pair {x : Plane} (h : AlgebraicIndependent K x)
    (a b : Fin 2) : AlgebraicIndependent K ![x a,x b] ↔ a ≠ b := by
  refine ⟨fun he e => ?_,fun he => ?_⟩
  · subst b
    exact (show (0:Fin 2) ≠ 1 from by decide) (he.injective rfl)
  · have hi : Function.Injective ![a,b] := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    exact (show x ∘ ![a,b] = ![x a,x b] by ext i; fin_cases i <;> rfl) ▸ h.comp _ hi

end PeriodDimension
