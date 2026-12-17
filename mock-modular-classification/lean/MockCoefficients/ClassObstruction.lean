module

public import MockCoefficients.PolynomialSection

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

/-- Recover the scalar primitive on the diagonal from a section whose
differential has no antiholomorphic component. -/
theorem Maass.diagonal_primitive (h : Maass M r F G)
    {S : ℂ → ℂ → ℂ} (hs : PolynomialSection Γ r S)
    (he : ∀ x, ∀ u ∈ upper, ∀ v, fderiv ℝ (S x) u v = bolForm r (bol r F) x u v) :
    let P := fun u => S u u
    (∀ u ∈ upper, DifferentiableAt ℂ P u) ∧ restrictH (bol r P) = restrictH (bol r F) := by
  obtain ⟨d,c⟩ := h.at_infinity
  let H := plus M r F G
  have hp : ∀ u ∈ upper, DifferentiableAt ℂ H u := fun _ hu => c.holo h.toWithShadow hu
  have hh := holo_shadow r hp
  obtain ⟨p,hd,ha⟩ := primitive_difference hh hs.poly hs.diff
    (fun x u hu v => by rw [he x u hu v,bolForm,bolForm,c.bol_eq h.toWithShadow hu])
  let Q := fun u => p.eval u
  have hl (u : ℂ) (hu : u ∈ upper) : (fun t => S t t) =ᶠ[𝓝 u] H+Q :=
    (upper_open.eventually_mem hu).mono ha
  constructor
  · intro u hu
    exact ((hp u hu).add (p.hasDerivAt u).differentiableAt).congr_of_eventuallyEq (hl u hu)
  · funext z
    change bol r (fun t => S t t) z = bol r F z
    rw [c.bol_eq h.toWithShadow z.im_pos,bol,bol,(iter_congr (hl z z.im_pos) (r+1)).eq_of_nhds,
      iter_add (hh.smooth _ z.im_pos) (poly_smooth p z),polynomial_next hd,add_zero]

/-- The ordinary differential class of the normalized derivative
vanishes precisely for zero shadow, including at any intermediate level. -/
theorem Maass.class_zero_iff (h : Maass M r F G)
    (hle : CongruenceSubgroup.Gamma M ≤ Γ) (hi : ∀ γ ∈ Γ, restrictH F ∣[-(r:ℤ)] γ = restrictH F) :
    (exactForms Γ r).mkQ (bolForm r (bol r F)) = 0 ↔ restrictH G = 0 := by
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨S,hs,he⟩
    obtain ⟨hd,hb⟩ := h.diagonal_primitive hs he
    have ht := fun γ (hγ : γ ∈ CongruenceSubgroup.Gamma M) => hs.diagonal γ (hle hγ)
    exact h.primitive_iff.mp ⟨M,fun u => S u u,h.level,hd,ht,
      h.automatic_growth (holo_shadow r hd) ht hb,hb⟩
  · intro hz
    have hp := holo_shadow r (h.holomorphic_part hz)
    exact ⟨sectionAt F r,hp.section_poly hi,fun x u hu v => holo_section hp hu x v⟩

theorem Maass.anti_zero_iff (h : Maass M r F G)
    (hle : CongruenceSubgroup.Gamma M ≤ Γ) (hi : ∀ γ ∈ Γ, restrictH F ∣[-(r:ℤ)] γ = restrictH F) :
    (exactForms Γ r).mkQ (antiForm r G) = 0 ↔ restrictH G = 0 := by
  rw [← h.class_zero_iff hle hi,h.toWithShadow.class_relation hi,neg_eq_zero]

end Jet
end MockCoefficients
