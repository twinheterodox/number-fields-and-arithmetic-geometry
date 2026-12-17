module

public import MockCoefficients.MaassCusps

@[expose] public section
noncomputable section
namespace MockCoefficients
open Finset Function

namespace Jet
open Complex Projection Filter Arcs
open UpperHalfPlane hiding I
open scoped ComplexConjugate Topology ContDiff Classical Matrix MatrixGroups Modular ModularForm

variable {M r : ℕ} {F G : ℂ → ℂ}

theorem WithShadow.invariant_shadow (h : WithShadow r F G) {g : Change}
    (hi : restrictH F ∣[-(r:ℤ)] g = restrictH F) :
    restrictH G ∣[((r+2:ℕ):ℤ)] g = restrictH G := by
  rw [← cuspShadow_eq]
  funext u
  have he : fderiv ℝ (Jet.acted g r F) (u:ℂ) = fderiv ℝ F (u:ℂ) := (acted_same hi u).fderiv_eq
  change cuspShadow g r G u = G u
  rw [← (h.acted g).shadow _ u.im_pos,← h.shadow _ u.im_pos,xi,xi,anti,anti,he]

theorem Maass.shadow_invariant (h : Maass M r F G) :
    Invariant (CongruenceSubgroup.Gamma M) (r+2) G :=
  fun g hg => h.toWithShadow.invariant_shadow (h.invariant g hg)

def Maass.shadowForm (h : Maass M r F G) :
    CuspForm (CongruenceSubgroup.Gamma M) ((r+2:ℕ):ℤ) where
  toFun := restrictH G
  slash_action_eq' := by
    rintro _ ⟨g,hg,rfl⟩
    exact h.shadow_invariant g hg
  holo' := restrict_holo h.holo
  zero_at_cusps' := by
    intro c hc
    have hc' : IsCusp c 𝒮ℒ := hc.mono (by rintro _ ⟨g,_,rfl⟩; exact ⟨g,rfl⟩)
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc']
    exact fun g _ => h.vanishes g

theorem Maass.shadowForm_apply (h : Maass M r F G) (u : ℍ) :
    h.shadowForm u = G u := by
  rfl

theorem Maass.at_infinity (h : Maass M r F G) :
    ∃ d, CuspData M d F G := by
  have hF := h.growth 1
  have hG := h.vanishes 1
  rw [SlashAction.slash_one] at hF hG
  obtain ⟨d,hd⟩ := clear_polar h.level hF
  have ht : ModularGroup.T ^ (M:ℤ) ∈ CongruenceSubgroup.Gamma M := by
    simpa only [Int.natAbs_natCast] using
      CongruenceSubgroup.ModularGroup_T_pow_mem_Gamma M M dvd_rfl
  exact ⟨d,by exact_mod_cast h.level,translate_period (h.invariant _ ht),hd,hG⟩

theorem Maass.cusp_formula (h : Maass M r F G) (s : Change) :
    ∃ d, Expansion M d (differentiated r F s) ∧
      entry M d (differentiated r F s) d = 0 ∧
      ∀ u : ℍ, HasSum (fun n : ℕ => (((n:ℂ)-d)/M)^(r+1) * atCoeff M d r F G s n *
        exp (scale * ((n:ℂ)-d) * u / M)) (differentiated r F s u) := by
  obtain ⟨d,c⟩ := h.cusp s
  refine ⟨d,c.expansion h.toWithShadow,c.zero_constant h.toWithShadow,fun u => ?_⟩
  simpa only [ofReal_natCast] using c.eq_der h.toWithShadow u

end Jet

end MockCoefficients
