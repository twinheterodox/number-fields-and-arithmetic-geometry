module

public import MockCoefficients.MixedSolution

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

open OAI.NumberTheory.Transcendence.MixedTate CongruenceSubgroup
open scoped MatrixGroups Manifold

def CuspSeries (M r : ℕ) (F : ℂ → ℂ) :=
  ∀ γ : Change, ∃ a, QSeries M (cuspShadow γ r F) a ∧ a 0 = 0

theorem CuspSeries.one (h : CuspSeries M r F) :
    ∃ a, QSeries M F a ∧ a 0 = 0 := by
  obtain ⟨a,ha,he⟩ := h 1
  have hs := cuspShadow_eq 1 r F
  rw [SlashAction.slash_one] at hs
  refine ⟨a,⟨ha.pos,fun u hu => ?_⟩,he⟩
  have hx : cuspShadow 1 r F u = F u := congrFun hs ⟨u,hu⟩
  rw [← hx]
  exact ha.sum u hu

theorem cusp_series_of_form [NeZero M] {f : CuspForm (Gamma1 M) ((r+2:ℕ):ℤ)}
    (hf : restrictH F = (f : ℍ → ℂ)) : CuspSeries M r F := by
  have hi : Modular.InvAt ((r+2:ℕ):ℤ) (CongruenceSubgroup.Gamma M) (restrictH F) := by
    rw [hf]
    exact fun γ hγ => Modular.invAt f γ (Modular.gamma_le_gamma1 _ hγ)
  have hd : MDiff (restrictH F) := by rw [hf]; exact f.holo'
  have hh (u) (hu : u ∈ upper) : DifferentiableAt ℂ F u := by
    apply (UpperHalfPlane.mdifferentiableAt_iff.mp (hd ⟨u,hu⟩)).congr_of_eventuallyEq
    filter_upwards [upper_open.eventually_mem hu] with x hx
    rw [comp_ofComplex_of_im_pos _ _ hx]
    rfl
  intro γ
  let U := cuspShadow γ r F
  have hu (u) (h : u ∈ upper) : DifferentiableAt ℂ U u := by
    let z : ℍ := ⟨u,h⟩
    have hp : mob γ u ∈ upper := by
      change mob γ z ∈ upper
      rw [mob_eq]
      exact (γ • z : ℍ).im_pos
    have hg : DifferentiableAt ℂ (mob γ) u :=
      (frac_deriv (det_one γ) (den_ne γ z)).differentiableAt
    exact ((hh _ hp).comp u hg).div ((lin_deriv _ _ u).differentiableAt.pow _)
      (pow_ne_zero _ (den_ne γ z))
  have ht : ModularGroup.T ^ (M:ℤ) ∈ CongruenceSubgroup.Gamma M := by
    simpa only [Int.natAbs_natCast] using ModularGroup_T_pow_mem_Gamma M M dvd_rfl
  have hp : ∀ u ∈ upper, U (u+(M:ℝ)) = U u := by
    apply translate_period (k := ((r+2:ℕ):ℤ))
    unfold U
    rw [cuspShadow_eq]
    exact hi.slash_SL γ _ ht
  have hz : IsZeroAtImInfty (restrictH U) := by
    unfold U
    rw [cuspShadow_eq,hf]
    exact CuspFormClass.zero_at_infty_slash f γ
  have hm : 0 < (M:ℝ) := by exact_mod_cast NeZero.pos M
  have hq : QSeries M U (shadowCoeff M U) := by
    refine ⟨hm,fun u h => ?_⟩
    exact hasSum_qExpansion hm (restrict_period hp) (restrict_holo hu)
      (ZeroAtFilter.boundedAtFilter hz) ⟨u,h⟩
  exact ⟨_,hq,tendsto_nhds_unique (tendsto_atImInfty_of_hasSum_qExpansion hm hq.atH) hz⟩

theorem CuspSeries.vanishes (h : CuspSeries M r F) (γ : Change) :
    IsZeroAtImInfty (restrictH F ∣[((r+2:ℕ):ℤ)] γ) := by
  obtain ⟨a,ha,h0⟩ := h γ
  rw [← cuspShadow_eq]
  have ht := tendsto_atImInfty_of_hasSum_qExpansion ha.pos ha.atH
  rw [h0] at ht
  exact ht

end Jet
end MockCoefficients
