module

public import MockCoefficients.WeightZeroPeak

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
variable {H : ℂ → ℂ} {Γ : Subgroup Change}

theorem Solution.constant (hs : Solution r F H G) (hi : Principal M r F)
    (hh : CuspSeries M r H) (hg : CuspSeries M r G) :
    ∃ c, ∀ u ∈ upper, F u = c := by
  rcases Nat.eq_zero_or_pos r with rfl|hr
  · exact ⟨F I,fun u hu => hs.weight_zero_const hi hh hg ⟨u,hu⟩ ⟨I,by simp⟩⟩
  have hv := negative_vanish (hs.maass hi hh hg) hr (hs.bounded hi hh hg)
  exact ⟨0,fun u hu => congrFun hv ⟨u,hu⟩⟩

/-- A holomorphic and an antiholomorphic cusp differential cannot
cancel modulo ordinary exact polynomial-valued differentials. -/
theorem exact_cusp_pair (hh : CuspSeries M r H) (hg : CuspSeries M r G)
    (hle : CongruenceSubgroup.Gamma M ≤ Γ)
    (he : bolForm r H + antiForm r G ∈ exactForms Γ r) :
    restrictH H = 0 ∧ restrictH G = 0 := by
  obtain ⟨F,hs,hi⟩ := solution_of_exact hh hg hle he
  obtain ⟨c,hc⟩ := hs.constant hi hh hg
  have hk (u : ℍ) : F =ᶠ[𝓝 (u:ℂ)] fun _ => c :=
    (upper_open.eventually_mem (show (u:ℂ) ∈ upper from u.im_pos)).mono hc
  constructor
  · funext u
    change H u = 0
    rw [← hs.derivative _ u.im_pos,bol,(iter_congr (hk u) (r+1)).eq_of_nhds]
    have hx : (fun _ : ℂ => c) = fun z : ℂ => (Polynomial.C c).eval z := by simp
    rw [hx,polynomial_next (by simp),zero_div]
  · funext u
    change G u = 0
    rw [← hs.shadow _ u.im_pos,xi,anti,(hk u).fderiv_eq]
    simp

theorem CuspSeries.scale (h : CuspSeries M r F) (c : ℂ) : CuspSeries M r (c • F) := by
  intro γ
  obtain ⟨a,ha,hz⟩ := h γ
  refine ⟨fun n => c * a n,⟨ha.pos,fun u hu => ?_⟩,by simp [hz]⟩
  simpa only [cuspShadow,Pi.smul_apply,smul_eq_mul,mul_div_assoc,mul_assoc] using
    (ha.sum u hu).mul_left c

theorem antiClass_smul (Γ : Subgroup Change) (r : ℕ) (G : ℂ → ℂ) (c : ℂ) :
    antiClass Γ r (c • G) = conj c • antiClass Γ r G := by
  rw [antiClass,antiClass,← map_smul]
  congr 1
  funext x z v
  simp [antiDifferential,mul_assoc]

theorem cusp_pair_injective (hh : CuspSeries M r H) (hg : CuspSeries M r G)
    (hle : CongruenceSubgroup.Gamma M ≤ Γ)
    (he : holClass Γ r H + antiClass Γ r G = 0) :
    restrictH H = 0 ∧ restrictH G = 0 := by
  have hk : bolForm r ((bolScale r)⁻¹ • H) + antiForm r ((conj (amp r))⁻¹ • G) ∈
      exactForms Γ r := by
    rw [← Submodule.Quotient.mk_eq_zero,← Submodule.mkQ_apply,map_add,bolForm_class,
      antiForm_class,map_smul,antiClass_smul,map_inv₀,starRingEnd_self_apply,
      smul_inv_smul₀ (bolScale_ne r),smul_inv_smul₀ (amp_ne r)]
    exact he
  obtain ⟨ha,hb⟩ := exact_cusp_pair (hh.scale _) (hg.scale _) hle hk
  change (bolScale r)⁻¹ • restrictH H = 0 at ha
  change (conj (amp r))⁻¹ • restrictH G = 0 at hb
  exact ⟨(smul_eq_zero.mp ha).resolve_left (inv_ne_zero (bolScale_ne r)),
    (smul_eq_zero.mp hb).resolve_left (inv_ne_zero (by simpa using amp_ne r))⟩

end Jet
end MockCoefficients
