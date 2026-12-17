module

public import MockCoefficients.AutomaticGrowth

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

open Polynomial

/-- A section of the polynomial local system, in the affine coordinate X. -/
structure PolynomialSection (Γ : Subgroup Change) (r : ℕ) (S : ℂ → ℂ → ℂ) : Prop where
  poly : ∀ u ∈ upper, ∃ p : ℂ[X], p.natDegree ≤ r ∧ ∀ x, S x u = p.eval x
  diff : ∀ x, DifferentiableOn ℝ (S x) upper
  transform : ∀ γ ∈ Γ, ∀ z : ℍ, ∀ x : ℂ, den γ x ≠ 0 →
    den γ x ^ r * S (mob γ x) (γ • z : ℍ) = S x z

variable {Γ : Subgroup Change} {S T : ℂ → ℂ → ℂ}

theorem PolynomialSection.add (hs : PolynomialSection Γ r S) (ht : PolynomialSection Γ r T) :
    PolynomialSection Γ r (S+T) := by
  refine ⟨?_,fun x => (hs.diff x).add (ht.diff x),?_⟩
  · intro u hu
    obtain ⟨p,hp,he⟩ := hs.poly u hu
    obtain ⟨q,hq,hf⟩ := ht.poly u hu
    exact ⟨p+q,natDegree_add_le_of_degree_le hp hq,fun x => by simp [he,hf]⟩
  · intro γ hγ z x hx
    simp only [Pi.add_apply,mul_add,hs.transform γ hγ z x hx,ht.transform γ hγ z x hx]

theorem PolynomialSection.smul (hs : PolynomialSection Γ r S) (c : ℂ) :
    PolynomialSection Γ r (c • S) := by
  refine ⟨?_,fun x => (hs.diff x).const_smul c,?_⟩
  · intro u hu
    obtain ⟨p,hp,he⟩ := hs.poly u hu
    exact ⟨C c*p,(natDegree_C_mul_le _ _).trans hp,fun x => by simp [he]⟩
  · intro γ hγ z x hx
    simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm (den γ x ^ r) c,hs.transform γ hγ z x hx]

theorem PolynomialSection.diagonal (hs : PolynomialSection Γ r S) (γ : Change) (hγ : γ ∈ Γ) :
    restrictH (fun u => S u u) ∣[-(r:ℤ)] γ = restrictH (fun u => S u u) := by
  rw [← acted_eq]
  funext z
  change den γ z ^ r * S (mob γ z) (mob γ z) = S z z
  have hh := hs.transform γ hγ z z (den_ne γ z)
  rw [mob_eq γ z] at hh ⊢
  exact hh

theorem WithShadow.section_poly (h : WithShadow r F G)
    (hi : ∀ γ ∈ Γ, restrictH F ∣[-(r:ℤ)] γ = restrictH F) :
    PolynomialSection Γ r (sectionAt F r) :=
  ⟨fun u _ => ⟨approx F r u,approx_degree _ _ _,fun x => (approx_eval F r u x).symm⟩,
    section_diffOn h,fun γ hγ => h.equivariant (hi γ hγ)⟩

abbrev Differential := ℂ → ℂ → ℂ → ℂ

/-- Quotient by ordinary exact differentials. Only closed equivariant
differentials will be used as representatives of cohomology classes. -/
def exactForms (Γ : Subgroup Change) (r : ℕ) : Submodule ℂ Differential where
  carrier := {alpha | ∃ S, PolynomialSection Γ r S ∧
    ∀ x, ∀ u ∈ upper, ∀ v, fderiv ℝ (S x) u v = alpha x u v}
  zero_mem' := by
    refine ⟨0,⟨fun _ _ => ⟨0,by simp,fun _ => by simp⟩,fun _ => differentiableOn_const _,?_⟩,?_⟩
    · intros; simp
    · intros; simp
  add_mem' := by
    rintro alpha beta ⟨S,hs,he⟩ ⟨T,ht,hf⟩
    refine ⟨S+T,hs.add ht,fun x u hu v => ?_⟩
    rw [Pi.add_apply,fderiv_add ((hs.diff x).differentiableAt (upper_open.mem_nhds hu))
      ((ht.diff x).differentiableAt (upper_open.mem_nhds hu)),_root_.add_apply,he _ _ hu,hf _ _ hu]
    rfl
  smul_mem' := by
    rintro c alpha ⟨S,hs,he⟩
    refine ⟨c • S,hs.smul c,fun x u hu v => ?_⟩
    rw [Pi.smul_apply,fderiv_const_smul ((hs.diff x).differentiableAt (upper_open.mem_nhds hu)),
      _root_.smul_apply,he _ _ hu]
    rfl

abbrev DifferentialClass (Γ : Subgroup Change) (r : ℕ) :=
  Differential ⧸ exactForms Γ r

def antiForm (r : ℕ) (G : ℂ → ℂ) (X z v : ℂ) :=
  (I / (2*(2*I)^r) * conj (G z) * (X-conj z)^r) * conj v

theorem WithShadow.class_relation (h : WithShadow r F G)
    (hi : ∀ γ ∈ Γ, restrictH F ∣[-(r:ℤ)] γ = restrictH F) :
    (exactForms Γ r).mkQ (bolForm r (bol r F)) = -(exactForms Γ r).mkQ (antiForm r G) := by
  rw [← add_eq_zero_iff_eq_neg,← map_add]
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact ⟨sectionAt F r,h.section_poly hi,fun x u hu v => h.exact_differential hu x v⟩

end Jet
end MockCoefficients
