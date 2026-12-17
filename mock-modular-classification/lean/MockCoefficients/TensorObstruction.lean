module

public import MockCoefficients.TensorDiscrepancy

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
open OAI.NumberTheory.Transcendence.MumfordTate.CForms
open scoped Matrix MatrixGroups
variable {Γ : Subgroup Change}

variable {V : Eichler.Index r → ℂ → ℂ}

theorem tensorPrimitive.vanish (h : tensorPrimitive r F V)
    (hi : ∀ γ ∈ Γ, restrictH F ∣[((r+2:ℕ):ℤ)] γ = restrictH F)
    (hc : isBoundary Γ (discrepancy V)) : holClass Γ r F = 0 := by
  obtain ⟨c,hc⟩ := hc
  apply (h.sub_const c).exact
  intro γ hγ z b
  have he := (h.discrepancy_eq (hi γ hγ) b z).trans (hc γ hγ b)
  simp only [mul_sub,sum_sub_distrib]
  linear_combination he

theorem Maass.nonzero_discrepancy (h : Maass M r F G) (hne : restrictH G ≠ 0)
    (hv : tensorPrimitive r (bol r F) V) :
    ¬ isBoundary (CongruenceSubgroup.Gamma M) (discrepancy V) := by
  intro hc
  apply hne
  apply (h.holClass_iff le_rfl h.invariant).mp
  exact hv.vanish (fun γ hg => h.toWithShadow.bol_modular (h.invariant γ hg)) hc

theorem Maass.eichler_obstruction (h : Maass M r F G) (hne : restrictH G ≠ 0) :
    ∃ V, tensorPrimitive r (bol r F) V ∧
      ¬ isBoundary (CongruenceSubgroup.Gamma M) (discrepancy V) := by
  obtain ⟨V,hv⟩ := all_tensor_primitives
    (F := bol r F) (fun _ hz => (h.toWithShadow.bol_holo hz).differentiableWithinAt) r
  exact ⟨V,hv,h.nonzero_discrepancy hne hv⟩

end Jet
end MockCoefficients
