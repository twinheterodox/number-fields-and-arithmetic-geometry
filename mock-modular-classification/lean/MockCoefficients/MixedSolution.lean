module

public import MockCoefficients.LocalPrimitive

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
variable {H P : ℂ → ℂ} {Γ : Subgroup Change} {S : ℂ → ℂ → ℂ}

structure Solution (r : ℕ) (F H G : ℂ → ℂ) : Prop extends WithShadow r F G where
  derivative : ∀ u ∈ upper, bol r F u = H u

theorem Solution.form (h : Solution r F H G) (x : ℂ) (hu : z ∈ upper) (v : ℂ) :
    fderiv ℝ (sectionAt F r x) z v = (bolForm r H + antiForm r G) x z v := by
  rw [h.exact_differential hu,h.derivative _ hu]
  rfl

theorem Solution.diagonal (h : Solution r F H G)
    (hp : ∀ u ∈ upper, ∃ p : ℂ[X], p.natDegree ≤ r ∧ ∀ x, S x u = p.eval x)
    (hd : ∀ x, DifferentiableOn ℝ (S x) upper)
    (he : ∀ x, ∀ u ∈ upper, ∀ v, fderiv ℝ (S x) u v = (bolForm r H + antiForm r G) x u v) :
    ∃ p : ℂ[X], p.natDegree ≤ r ∧ ∀ u ∈ upper, S u u = F u + p.eval u := by
  have hi : I ∈ upper := by change 0 < I.im; simp
  obtain ⟨q,hq,eq⟩ := hp I hi
  refine ⟨q - approx F r I, (natDegree_sub_le _ _).trans (max_le hq (approx_degree _ _ _)),?_⟩
  intro u hu
  have hs : IsPreconnected upper := (convex_halfSpace_im_gt 0).isPreconnected
  obtain ⟨a,ha⟩ := upper_open.exists_eq_add_of_fderiv_eq hs (hd u) (section_diffOn h.toWithShadow u)
    (fun t ht => ContinuousLinearMap.ext fun v => (he u t ht v).trans (h.form u ht v).symm)
  have hi' : S u I = sectionAt F r u I + a := ha hi
  rw [eval_sub,← eq,approx_eval,hi',add_sub_cancel_left,← section_diagonal F r u]
  exact ha hu

theorem Solution.polynomial (h : Solution r F H G) {p : ℂ[X]} (hd : p.natDegree ≤ r)
    (he : ∀ u ∈ upper, P u = F u + p.eval u) : Solution r P H G := by
  let Q := fun u => p.eval u
  have hl (u : ℂ) (hu : u ∈ upper) : P =ᶠ[𝓝 u] F+Q := (upper_open.eventually_mem hu).mono he
  refine ⟨⟨fun u hu => ((h.smooth u hu).add (poly_smooth p u)).congr_of_eventuallyEq (hl u hu),
    h.holo,fun u hu => ?_⟩,fun u hu => ?_⟩
  · rw [xi_db,← h.shadow u hu,xi_db,db,diff_congr (hl u hu),
      diff_add ((h.smooth u hu).differentiableAt (by simp)) ((poly_smooth p u).differentiableAt (by simp)),
      show diff I Q u = 0 from db_holo (p.hasDerivAt u).differentiableAt,add_zero]
  · rw [← h.derivative u hu,bol,bol,(iter_congr (hl u hu) (r+1)).eq_of_nhds,
      iter_add (h.smooth u hu) (poly_smooth p u),polynomial_next hd,add_zero]

theorem Solution.slash (h : Solution r F H G) (γ : Change) :
    Solution r (acted γ r F) (cuspShadow γ r H) (cuspShadow γ r G) := by
  refine ⟨h.toWithShadow.acted γ,fun u hu => ?_⟩
  have hh : restrictH (bol r F) = restrictH H := funext fun z => h.derivative _ z.im_pos
  have he := h.toWithShadow.bol_slash γ
  rw [hh,← cuspShadow_eq] at he
  exact congrFun he ⟨u,hu⟩

theorem Solution.period_unique {t : ℝ} (ht : 0 < t)
    (h : Solution r F H G) (k : Solution r P H G)
    (hf : ∀ u ∈ upper, F (u+t) = F u) (hk : ∀ u ∈ upper, P (u+t) = P u) :
    ∃ c : ℂ, ∀ u ∈ upper, P u = F u + c := by
  obtain ⟨p,_,ha⟩ := h.diagonal (S := sectionAt P r)
    (fun u _ => ⟨approx P r u,approx_degree _ _ _,fun x => (approx_eval P r u x).symm⟩)
    (section_diffOn k.toWithShadow) (fun x _ hu v => k.form x hu v)
  have hb (u) (hu : u ∈ upper) := (section_diagonal P r u).symm.trans (ha u hu)
  have hc : p = C (p.eval I) := by
    apply periodic_polynomial ht
    intro u hu
    have hu' : u+t ∈ upper := by change 0 < (u+t).im; simpa using (show 0 < u.im from hu)
    have hx := hk u hu
    rw [hb _ hu',hb _ hu,hf u hu] at hx
    exact add_left_cancel hx
  exact ⟨p.eval I,fun u hu => by rw [hb u hu,congrArg (Polynomial.eval u) hc,eval_C]⟩

end Jet
end MockCoefficients
