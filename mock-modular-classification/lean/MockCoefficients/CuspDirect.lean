module

public import MockCoefficients.CuspInjection

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Jet
open Complex Projection Filter Function
open scoped ComplexConjugate Topology ContDiff Classical

open UpperHalfPlane hiding I
open Arcs Coordinates Finset
open scoped Modular ModularForm

variable {M r q w d : ℕ} {F G : ℂ → ℂ} {z : ℂ}

open CongruenceSubgroup
variable {Γ : Subgroup Change} {H : ℂ → ℂ}

abbrev CuspSpace (M r : ℕ) := CuspForm (Gamma1 M) ((r+2:ℕ):ℤ)
abbrev Coh (M r : ℕ) := DifferentialClass (Gamma1 M) r

def cuspFun (M r : ℕ) : CuspSpace M r →ₗ[ℂ] (ℍ → ℂ) where
  toFun g := g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def positiveClass (M r : ℕ) : CuspSpace M r →ₗ[ℂ] Coh M r :=
  (classAt (Gamma1 M) r).comp (cuspFun M r)

theorem negative_add (M r : ℕ) (f g : CuspSpace M r) :
    antiClass (Gamma1 M) r ((↑(f+g) : ℍ → ℂ) ∘ ofComplex) =
      antiClass (Gamma1 M) r ((f : ℍ → ℂ) ∘ ofComplex) +
      antiClass (Gamma1 M) r ((g : ℍ → ℂ) ∘ ofComplex) := by
  simp only [antiClass,← map_add]
  congr 1
  funext x z v
  simp [antiDifferential,add_mul]

def negativeClass (M r : ℕ) : CuspSpace M r →ₛₗ[starRingEnd ℂ] Coh M r where
  toFun g := antiClass (Gamma1 M) r ((g : ℍ → ℂ) ∘ ofComplex)
  map_add' := negative_add M r
  map_smul' c f := antiClass_smul (Gamma1 M) r ((f : ℍ → ℂ) ∘ ofComplex) c

theorem antiClass_congr (Γ : Subgroup Change) (r : ℕ) (h : restrictH F = restrictH G) :
    antiClass Γ r F = antiClass Γ r G := by
  rw [antiClass,antiClass,← sub_eq_zero,← map_sub,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  obtain ⟨S,hs,he⟩ := (exactForms Γ r).zero_mem
  refine ⟨S,hs,fun x u hu v => ?_⟩
  have hx : F u = G u := congrFun h ⟨u,hu⟩
  rw [he _ _ hu]
  simp [antiDifferential,hx]

theorem extension_restrict (f : ℍ → ℂ) : restrictH (f ∘ ofComplex) = f := by
  funext z
  simp [restrictH]

theorem negativeClass_eq {f : CuspSpace M r} (hf : restrictH F = (f : ℍ → ℂ)) :
    negativeClass M r f = antiClass (Gamma1 M) r F :=
  antiClass_congr _ _ ((extension_restrict f).trans hf.symm)

theorem positiveClass_eq {f : CuspSpace M r} (hf : restrictH F = (f : ℍ → ℂ)) :
    positiveClass M r f = holClass (Gamma1 M) r F :=
  holClass_congr _ _ ((extension_restrict f).trans hf.symm)

theorem cusp_direct [NeZero M] {g h : CuspSpace M r}
    (he : positiveClass M r g + negativeClass M r h = 0) :
    g = 0 ∧ h = 0 := by
  obtain ⟨ha,hb⟩ := cusp_pair_injective
    (cusp_series_of_form (f := g) (extension_restrict g))
    (cusp_series_of_form (f := h) (extension_restrict h))
    (OAI.NumberTheory.Transcendence.MixedTate.Modular.gamma_le_gamma1 M) he
  rw [extension_restrict] at ha hb
  exact ⟨DFunLike.coe_injective ha,DFunLike.coe_injective hb⟩

theorem cusp_unique [NeZero M] {g h g' h' : CuspSpace M r}
    (he : positiveClass M r g + negativeClass M r h =
      positiveClass M r g' + negativeClass M r h') :
    g = g' ∧ h = h' := by
  have hx : positiveClass M r (g-g') + negativeClass M r (h-h') = 0 := by
    rw [map_sub,map_sub,sub_add_sub_comm,he,sub_self]
  exact ⟨sub_eq_zero.mp (cusp_direct hx).1,sub_eq_zero.mp (cusp_direct hx).2⟩

end Jet
end MockCoefficients
