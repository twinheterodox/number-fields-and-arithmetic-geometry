module

public import MockCoefficients.ComparisonClass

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

variable {Γ Δ : Subgroup Change}

/-- A linear substitution in the polynomial coordinate and a real linear
map on the base inducing pullback from Γ to Δ. -/
structure Substitution (Γ Δ : Subgroup Change) where
  a : ℂ
  base : ℂ →L[ℝ] ℂ
  pos : ∀ z ∈ upper, base z ∈ upper
  lift : ∀ γ ∈ Δ, ∃ g ∈ Γ, (∀ x, den g (a*x) = den γ x) ∧
    (∀ x, mob g (a*x) = a * mob γ x) ∧ (∀ z, mob g (base z) = base (mob γ z))

def Substitution.pullForm (D : Substitution Γ Δ) : Differential →ₗ[ℂ] Differential where
  toFun A x u v := A (D.a*x) (D.base u) (D.base v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem Substitution.pullSection (D : Substitution Γ Δ) {S : ℂ → ℂ → ℂ}
    (hs : PolynomialSection Γ r S) :
    PolynomialSection Δ r (fun x => S (D.a*x) ∘ D.base) := by
  constructor
  · intro u hu
    obtain ⟨p,hp,he⟩ := hs.poly _ (D.pos u hu)
    refine ⟨p.comp (C D.a * X),natDegree_comp_le.trans ?_,fun x => ?_⟩
    · exact (Nat.mul_le_mul hp ((natDegree_C_mul_le _ _).trans natDegree_X.le)).trans
        (Nat.mul_one _).le
    · simp [eval_comp,he]
  · intro x
    exact (hs.diff _).comp D.base.differentiable.differentiableOn (fun u hu => D.pos u hu)
  · intro γ hγ z x hx
    obtain ⟨g,hg,hd,hm,hb⟩ := D.lift γ hγ
    let w : ℍ := ⟨_,D.pos _ z.im_pos⟩
    have hz : (↑(g • w : ℍ) : ℂ) = D.base (γ • z : ℍ) := by
      rw [← mob_eq,← mob_eq γ z]
      exact hb z
    have h := hs.transform g hg w (D.a*x) (by rwa [hd])
    rw [hd,hm,hz] at h
    exact h

theorem Substitution.pull_exact (D : Substitution Γ Δ) (r : ℕ) :
    exactForms Γ r ≤ (exactForms Δ r).comap D.pullForm := by
  rintro A ⟨S,hs,he⟩
  refine ⟨_,D.pullSection hs,fun x u hu v => ?_⟩
  have ht := (hs.diff (D.a*x)).differentiableAt (upper_open.mem_nhds (D.pos u hu))
  rw [fderiv_comp u ht D.base.differentiableAt,D.base.fderiv,ContinuousLinearMap.comp_apply,
    he _ _ (D.pos u hu)]
  rfl

def Substitution.pullClass (D : Substitution Γ Δ) (r : ℕ) :
    DifferentialClass Γ r →ₗ[ℂ] DifferentialClass Δ r :=
  (exactForms Γ r).mapQ (exactForms Δ r) D.pullForm (D.pull_exact r)

theorem Substitution.apply_class (D : Substitution Γ Δ) (r : ℕ) (A : Differential) :
    D.pullClass r ((exactForms Γ r).mkQ A) = (exactForms Δ r).mkQ (D.pullForm A) :=
  rfl

end Jet
end MockCoefficients
