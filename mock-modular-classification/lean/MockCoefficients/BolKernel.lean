module

public import MockCoefficients.GlobalPeak
public import Mathlib.NumberTheory.ModularForms.NormTrace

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

open scoped MatrixGroups
theorem bounded_of_no_pole {w : ℝ} {f : ℍ → ℂ}
    (h : Expansion w d f) (hn : ∀ i < d, entry w d f i = 0) : IsBoundedAtImInfty f := by
  have he : polarPart w d f = 0 := by
    funext u
    exact Finset.sum_eq_zero fun i hi => by rw [hn i (mem_range.mp hi),zero_mul]
  have ht := tail_tendsto h
  rw [he,sub_zero] at ht
  exact ht.isBigO_one ℝ

theorem Maass.kernel_bounded (h : Maass M r F G) (hz : restrictH (bol r F) = 0)
    (g : Change) : IsBoundedAtImInfty (restrictH F ∣[-(r:ℤ)] g) := by
  obtain ⟨d,c⟩ := h.cusp g
  have hn (i) (hi : i < d) : atCoeff M d r F G g i = 0 := by
    have he := c.derivative_coeff h.toWithShadow i
    rw [differentiated,hz,SlashAction.zero_slash,entry,
      show clear M d 0 = 0 by funext u; simp [clear],qExpansion_zero,map_zero] at he
    have hd : (i:ℂ)-d ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hi.ne)
    have hm : ((M:ℝ):ℂ) ≠ 0 := by exact_mod_cast h.level.ne'
    exact (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ (div_ne_zero hd hm))
  have hb := bounded_of_no_pole (CuspData.expansion c (h.toWithShadow.acted g)) hn
  have ht := Filter.ZeroAtFilter.boundedAtFilter (CuspData.tail c (h.toWithShadow.acted g)).zero
  rw [← acted_eq]
  have hf := Filter.BoundedAtFilter.add hb ht
  have he (A B : ℂ → ℂ) : restrictH (A-B) + restrictH B = restrictH A :=
    congrArg restrictH (sub_add_cancel A B)
  rw [plus,he] at hf
  exact hf

def barFun (F : ℂ → ℂ) (u : ℂ) := conj (F u)

theorem bar_slash (F : ℂ → ℂ) (g : Change) :
    restrictH (barFun F) ∣[(0:ℤ)] g = fun z => conj ((restrictH F ∣[(0:ℤ)] g) z) := by
  funext z
  simp [ModularForm.SL_slash_apply,restrictH,barFun]

theorem zero_weight_constant (h : Maass M 0 F G) (hz : restrictH (bol 0 F) = 0) :
    ∃ a : ℂ, restrictH F = Function.const ℍ a := by
  let : NeZero M := ⟨h.level.ne'⟩
  have hd (u) (hu : u ∈ upper) : DifferentiableAt ℂ (barFun F) u := by
    have hr : DifferentiableAt ℝ (barFun F) u :=
      conjCLE.differentiableAt.comp u ((h.smooth u hu).differentiableAt (by simp))
    apply holo_of_db_zero hr
    have hx := dz_conj_real hr
    rw [show (fun v => conj (barFun F v)) = F by funext v; simp [barFun]] at hx
    have he : bol 0 F u = 0 := congrFun hz ⟨u,hu⟩
    rw [bol,Nat.zero_add,iterate_one,div_eq_zero_iff] at he
    exact (map_eq_zero_iff _ (starRingEnd ℂ).injective).mp
      (hx.symm.trans (he.resolve_right (pow_ne_zero _ scale_ne)))
  let f : ModularForm (CongruenceSubgroup.Gamma M) 0 := {
    toFun := restrictH (barFun F)
    holo' := restrict_holo hd
    slash_action_eq' := by
      rintro _ ⟨g,hg,rfl⟩
      have hi : restrictH F ∣[(0:ℤ)] g = restrictH F := by simpa using h.invariant g hg
      change restrictH (barFun F) ∣[(0:ℤ)] g = restrictH (barFun F)
      rw [bar_slash,hi]
      rfl
    bdd_at_cusps' := by
      intro c hc
      have hc' : IsCusp c 𝒮ℒ := hc.mono (by rintro _ ⟨g,_,rfl⟩; exact ⟨g,rfl⟩)
      rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc']
      intro g _
      have hb : IsBoundedAtImInfty (restrictH F ∣[(0:ℤ)] g) := by
        simpa using h.kernel_bounded hz g
      change IsBoundedAtImInfty (restrictH (barFun F) ∣[(0:ℤ)] g)
      rw [bar_slash,isBoundedAtImInfty_iff]
      simpa only [norm_conj] using (isBoundedAtImInfty_iff.mp hb)
  }
  obtain ⟨a,he⟩ := ModularForm.eq_const_of_weight_zero f
  refine ⟨conj a,funext fun z => ?_⟩
  have ha : conj (F z) = a := congrFun he z
  exact (starRingEnd_self_apply (F z)).symm.trans (congrArg conj ha)

theorem Maass.kernel_shadow (h : Maass M r F G) (hz : restrictH (bol r F) = 0) :
    restrictH G = 0 := by
  have he : ∃ a : ℂ, restrictH F = Function.const ℍ a := by
    rcases Nat.eq_zero_or_pos r with rfl|hr
    · exact zero_weight_constant h hz
    exact ⟨0,negative_vanish h hr (h.kernel_bounded hz)⟩
  obtain ⟨a,ha⟩ := he
  funext u
  have hh : F =ᶠ[𝓝 (u:ℂ)] fun _ => a := (upper_open.eventually_mem
    (show (u:ℂ) ∈ upper from u.im_pos)).mono fun v hv => congrFun ha ⟨v,hv⟩
  change G u = 0
  rw [← h.shadow _ u.im_pos,xi,anti,hh.fderiv_eq]
  simp

end Jet
end MockCoefficients
