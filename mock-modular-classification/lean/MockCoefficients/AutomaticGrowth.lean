module

public import MockCoefficients.PrimitiveDifference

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

variable {P : ℂ → ℂ}

theorem CuspData.unique_holo {t : ℝ} (c : CuspData t d F G)
    (h : WithShadow r F G) (hp : WithShadow r P 0)
    (ht : ∀ u ∈ upper, P (u+t) = P u)
    (he : ∀ u ∈ upper, bol r P u = bol r F u) :
    ∃ a : ℂ, ∀ u ∈ upper, P u = plus t r F G u + a := by
  have hl := holo_shadow r (F := plus t r F G) (fun _ hu => c.holo h hu)
  obtain ⟨p,_,ha⟩ := bol_difference hl hp fun u hu => (he u hu).trans (c.bol_eq h hu)
  have hc : p = Polynomial.C (p.eval I) := by
    apply periodic_polynomial c.width
    intro u hu
    have hu' : u+t ∈ upper := by change 0 < (u+t).im; simpa using (show 0 < u.im from hu)
    have hx := (ht u hu)
    rw [ha _ hu',ha _ hu,plus,Pi.sub_apply,Pi.sub_apply,c.per u hu,(c.tail h).period u hu] at hx
    exact add_left_cancel hx
  exact ⟨p.eval I,fun u hu => by rw [ha u hu,congrArg (Polynomial.eval u) hc,Polynomial.eval_C]⟩

theorem CuspData.primitive_polar {t : ℝ} (c : CuspData t d F G)
    (h : WithShadow r F G) (hp : WithShadow r P 0)
    (ht : ∀ u ∈ upper, P (u+t) = P u)
    (he : ∀ u ∈ upper, bol r P u = bol r F u)
    (hf : Over ⊤ (restrictH F)) : Over ⊤ (restrictH P) := by
  obtain ⟨a,ha⟩ := c.unique_holo h hp ht he
  let U := correction t r (shadowCoeff t G)
  have hu : Tendsto (restrictH U) atImInfty (𝓝 0) := (c.tail h).zero
  have hv : Tendsto (fun z => a - restrictH U z) atImInfty (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).sub hu
  have hh : restrictH P = restrictH F + (fun z => a - restrictH U z) := by
    funext z
    change P z = F z + (a - U z)
    rw [ha _ z.im_pos,plus,Pi.sub_apply]
    change F z - U z + a = _
    ring
  rw [hh]
  exact .add hf (.bounded (hv.isBigO_one ℝ))

/-- Cusp growth for any modular holomorphic primitive of the Bol image
is forced by its differential. -/
theorem Maass.automatic_growth (h : Maass M r F G)
    (hp : WithShadow r P 0)
    (hi : ∀ γ ∈ CongruenceSubgroup.Gamma M, restrictH P ∣[-(r:ℤ)] γ = restrictH P)
    (he : restrictH (bol r P) = restrictH (bol r F)) :
    Polar ⊤ (-(r:ℤ)) (restrictH P) := by
  intro γ
  obtain ⟨d,c⟩ := h.cusp γ
  have hk := hp.acted γ
  rw [show cuspShadow γ r 0 = 0 by funext z; simp [cuspShadow]] at hk
  have ha := h.toWithShadow.acted γ
  have he' : restrictH (bol r (acted γ r P)) = restrictH (bol r (acted γ r F)) := by
    rw [hp.bol_slash,h.toWithShadow.bol_slash,he]
  rw [← acted_eq]
  refine CuspData.primitive_polar c ha hk (principal_period hi γ)
    (fun u hu => congrFun he' ⟨u,hu⟩) ?_
  rw [acted_eq]
  exact h.growth γ

end Jet
end MockCoefficients
