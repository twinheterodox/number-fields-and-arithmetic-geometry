module

public import MockCoefficients.PeriodicPeak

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

open ModularGroup
open scoped MatrixGroups
variable {t : ℝ}

/-- A real-valued invariant function which is the norm of a periodic
bounded holomorphic function in every chart attains its maximum. -/
theorem peak_from_charts {Γ : Subgroup Change} [Γ.FiniteIndex] {A : ℍ → ℝ}
    (hi : ∀ γ ∈ Γ, ∀ z : ℍ, A (γ • z) = A z)
    (hc : ∀ γ : Change, ∃ z : ℍ, ∀ w : ℍ, 1/2 ≤ w.im → A (γ • w) ≤ A (γ • z)) :
    ∃ z : ℍ, ∀ w, A w ≤ A z := by
  let g (i : Change ⧸ Γ) := i.out⁻¹
  choose z hz using fun i => hc (g i)
  let := Fintype.ofFinite (Change ⧸ Γ)
  obtain ⟨i,_,hm⟩ := exists_max_image univ (fun j => A (g j • z j)) univ_nonempty
  refine ⟨g i • z i,fun w => ?_⟩
  obtain ⟨γ,hγ,_⟩ := exists_one_half_le_im_smul_and_norm_denom_le w
  let j : Change ⧸ Γ := QuotientGroup.mk γ
  have hg : γ⁻¹ * j.out ∈ Γ := QuotientGroup.eq.mp (QuotientGroup.out_eq' j).symm
  have he : A w = A (g j • (γ • w)) := by
    rw [← hi _ hg (g j • (γ • w)),← mul_smul,← mul_smul]
    simp [g]
  exact he.le.trans ((hz j _ hγ).trans (hm j (mem_univ _)))

theorem chart_constant {Γ : Subgroup Change} [Γ.FiniteIndex] {A : ℍ → ℝ} (ht : 0 < t)
    (hi : ∀ γ ∈ Γ, ∀ z : ℍ, A (γ • z) = A z)
    (hc : ∀ γ : Change, ∃ U : ℂ → ℂ, (∀ u ∈ upper, U (u+t) = U u) ∧
      (∀ u ∈ upper, DifferentiableAt ℂ U u) ∧ IsBoundedAtImInfty (restrictH U) ∧
      ∀ z : ℍ, A (γ • z) = ‖U z‖) (w v : ℍ) : A w = A v := by
  have hm (γ : Change) : ∃ z : ℍ, ∀ u : ℍ, 1/2 ≤ u.im → A (γ • u) ≤ A (γ • z) := by
    obtain ⟨U,hp,hd,hb,he⟩ := hc γ
    obtain ⟨z,hz⟩ := periodic_max ht hp hd hb
    exact ⟨z,fun u hu => by rw [he,he]; exact hz u hu⟩
  obtain ⟨z,hz⟩ := peak_from_charts hi hm
  obtain ⟨U,_,hd,_,he⟩ := hc 1
  simp only [one_smul] at he
  have hm' : IsMaxOn (norm ∘ U) upper (z:ℂ) := by
    intro x hx
    change ‖U x‖ ≤ ‖U z‖
    simpa only [he] using hz (⟨x,hx⟩ : ℍ)
  have he' := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn
    (show IsPreconnected upper from (convex_halfSpace_im_gt 0).isPreconnected) upper_open
    (fun x hx => (hd x hx).differentiableWithinAt) (show (z:ℂ) ∈ upper from z.im_pos) hm'
  rw [he,he]
  exact (he' (show (w:ℂ) ∈ upper from w.im_pos)).trans (he' (show (v:ℂ) ∈ upper from v.im_pos)).symm

end Jet
end MockCoefficients
