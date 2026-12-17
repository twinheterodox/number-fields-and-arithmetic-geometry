module

public import MockCoefficients.OldLines
public import MockCoefficients.NormalizedSplit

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
variable {Γ : Subgroup Change}

/-- The class is unchanged by any extension across the real axis. -/
theorem holClass_congr (Γ : Subgroup Change) (r : ℕ) (h : restrictH F = restrictH G) :
    holClass Γ r F = holClass Γ r G := by
  change (exactForms Γ r).mkQ (holDifferential r F) = (exactForms Γ r).mkQ (holDifferential r G)
  rw [← sub_eq_zero,← map_sub,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  obtain ⟨S,hs,he⟩ := (exactForms Γ r).zero_mem
  refine ⟨S,hs,fun x u hu v => ?_⟩
  have hx : F u = G u := congrFun h ⟨u,hu⟩
  rw [he _ _ hu]
  simp [holDifferential,hx]

def classAt (Γ : Subgroup Change) (r : ℕ) : (ℍ → ℂ) →ₗ[ℂ] DifferentialClass Γ r where
  toFun f := holClass Γ r (f ∘ ofComplex)
  map_add' f g := (holClass Γ r).map_add (f ∘ ofComplex) (g ∘ ofComplex)
  map_smul' c f := (holClass Γ r).map_smul c (f ∘ ofComplex)

theorem classAt_restrict (Γ : Subgroup Change) (r : ℕ) (F : ℂ → ℂ) :
    classAt Γ r (restrictH F) = holClass Γ r F := by
  apply holClass_congr
  funext z
  simp [restrictH]

/-- The class of the sum of the arithmetic lift and cusp correction
is on the antiholomorphic side. The vanishing criterion uses the actual
shadow of the original Maass form. -/
theorem Maass.split_class (h : Maass M r F G)
    (hi : ∀ γ ∈ Gamma1 M, restrictH F ∣[-(r:ℤ)] γ = restrictH F)
    {b g : ℍ → ℂ} (he : restrictH (bol r F) = b + g) :
    let P := classAt (Gamma1 M) r
    P b + P g = (-amp r / bolScale r) • antiClass (Gamma1 M) r G ∧
    (P b + P g = 0 ↔ restrictH G = 0) := by
  dsimp only
  rw [← map_add,← he,classAt_restrict]
  exact ⟨h.toWithShadow.comparison hi,h.holClass_iff (OAI.NumberTheory.Transcendence.MixedTate.Modular.gamma_le_gamma1 _) hi⟩

end Jet
end MockCoefficients
