module

public import MockCoefficients.PeakCurvature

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
def heightNorm (r : ℕ) (f : ℍ → ℂ) (z : ℍ) := ‖f z‖^2 / z.im^r

theorem heightNorm_slash (r : ℕ) (f : ℍ → ℂ) (g : Change) (z : ℍ) :
    heightNorm r f (g • z) = heightNorm r (f ∣[-(r:ℤ)] g) z := by
  rw [heightNorm,heightNorm,ModularForm.SL_slash_apply,neg_neg,zpow_natCast,
    ModularGroup.im_smul_eq_div_normSq,normSq_eq_norm_sq,norm_mul,norm_pow,div_pow,div_div_eq_mul_div]
  rw [mul_pow,pow_right_comm]

theorem heightNorm_small (hr : 0 < r) {f : ℍ → ℂ} (hb : IsBoundedAtImInfty f)
    {b : ℝ} (hp : 0 < b) : ∃ H : ℝ, ∀ z : ℍ, H ≤ z.im → heightNorm r f z ≤ b := by
  obtain ⟨D,A,h⟩ := isBoundedAtImInfty_iff.mp hb
  refine ⟨max A (max 1 (D^2/b)),fun z hz => ?_⟩
  obtain ⟨ha,hz⟩ := max_le_iff.mp hz
  obtain ⟨hy,hd⟩ := max_le_iff.mp hz
  unfold heightNorm
  rw [div_le_iff₀ (pow_pos z.im_pos _),mul_comm]
  exact (pow_le_pow_left₀ (norm_nonneg _) (h z ha) _).trans
    (((div_le_iff₀ hp).mp hd).trans (mul_le_mul_of_nonneg_right
      (le_self_pow₀ hy hr.ne') hp.le))

theorem global_peak {Γ : Subgroup Change} [Γ.FiniteIndex] {f : ℍ → ℂ}
    (hr : 0 < r) (hf : Continuous f)
    (hi : ∀ g ∈ Γ, f ∣[-(r:ℤ)] g = f)
    (hb : ∀ g : Change, IsBoundedAtImInfty (f ∣[-(r:ℤ)] g))
    {z₀ : ℍ} (hz : f z₀ ≠ 0) :
    ∃ z : ℍ, f z ≠ 0 ∧ ∀ u, heightNorm r f u ≤ heightNorm r f z := by
  have hp : 0 < heightNorm r f z₀ :=
    div_pos (sq_pos_of_pos (norm_pos_iff.mpr hz)) (pow_pos z₀.im_pos _)
  let g (i : Change ⧸ Γ) := i.out⁻¹
  choose H hH using fun i => heightNorm_small hr (hb (g i)) hp
  let K (i : Change ⧸ Γ) := (fun u : ℍ => (g i) • u) '' truncatedFundamentalDomain (H i)
  have hk (i) : IsCompact (K i) := (isCompact_truncatedFundamentalDomain _).image
    (show Continuous (fun u : ℍ => g i • u) from continuous_const_smul (g i : GL (Fin 2) ℝ))
  have hc : Continuous (heightNorm r f) := (hf.norm.pow _).div
    (UpperHalfPlane.continuous_im.pow _) (fun u => pow_ne_zero _ u.im_ne_zero)
  obtain ⟨z,_,hm⟩ := ((isCompact_iUnion hk).insert z₀).exists_isMaxOn
    (Set.insert_nonempty _ _) hc.continuousOn
  have h0 : heightNorm r f z₀ ≤ heightNorm r f z := hm (Set.mem_insert _ _)
  refine ⟨z,fun he => (hp.trans_le h0).ne' (by simp [heightNorm,he]),fun u => ?_⟩
  obtain ⟨γ,hγ⟩ := exists_smul_mem_fd u
  let i : Change ⧸ Γ := QuotientGroup.mk γ
  have hg : γ⁻¹ * i.out ∈ Γ := QuotientGroup.eq.mp (QuotientGroup.out_eq' i).symm
  have he : f ∣[-(r:ℤ)] γ⁻¹ = f ∣[-(r:ℤ)] (g i) := by
    have hh := hi _ hg
    rw [show γ⁻¹ = (γ⁻¹ * i.out) * g i by simp [g],SlashAction.slash_mul,hh]
  have hu : heightNorm r f u = heightNorm r (f ∣[-(r:ℤ)] (g i)) (γ • u) := by
    rw [← he,← heightNorm_slash,inv_smul_smul]
  rw [hu]
  rcases le_total (H i) (γ • u).im with h|h
  · exact (hH i _ h).trans h0
  rw [← heightNorm_slash]
  exact hm (Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨i,γ • u,⟨hγ,h⟩,rfl⟩))

theorem negative_vanish (h : Maass M r F G) (hr : 0 < r)
    (hb : ∀ g : Change, IsBoundedAtImInfty (restrictH F ∣[-(r:ℤ)] g)) :
    restrictH F = 0 := by
  let : NeZero M := ⟨h.level.ne'⟩
  have hc : Continuous (restrictH F) := continuous_iff_continuousAt.mpr (fun u =>
    (h.smooth _ u.im_pos).continuousAt.comp UpperHalfPlane.continuous_coe.continuousAt)
  funext u
  by_contra hn
  obtain ⟨z,hz,hm⟩ := global_peak hr hc h.invariant hb (z₀ := u) hn
  apply peak_impossible h.toWithShadow hr z.im_pos (heightNorm r (restrictH F) z)
    (div_mul_cancel₀ _ (pow_ne_zero _ z.im_ne_zero)).symm hz
  intro v hv
  exact (div_le_iff₀ (pow_pos (show 0 < v.im from hv) r)).mp (hm ⟨v,hv⟩)

end Jet
end MockCoefficients
