module

public import MockCoefficients.DiskShadow

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Jet
open Complex Projection Filter Function MeasureTheory Metric
open scoped ComplexConjugate Topology ContDiff Classical


open UpperHalfPlane hiding I
open Arcs Coordinates

variable {r : ℕ} {F G : ℂ → ℂ}

theorem WithShadow.decay_of_bounded (h : WithShadow r F G)
    (hb : IsBoundedAtImInfty (restrictH F)) : IsZeroAtImInfty (restrictH G) := by
  obtain ⟨C,A,hc⟩ := isBoundedAtImInfty_iff.mp hb
  rw [isZeroAtImInfty_iff]
  intro ε hε
  let M := ‖∫ u, kernelWeight u‖
  have hm : 0 < M := norm_pos_iff.mpr mass_ne
  let L := C * ∫ u, ‖diff I (probe r) u‖
  have hp : 0 < ε * M / 2 := half_pos (mul_pos hε hm)
  refine ⟨2 * max A (max 1 (L / (ε*M/2))),fun z hz => ?_⟩
  have hs : max A (max 1 (L / (ε*M/2))) ≤ z.im/2 := by linarith
  obtain ⟨ha,hs⟩ := max_le_iff.mp hs
  obtain ⟨hy,hl⟩ := max_le_iff.mp hs
  have hi := (probe_test r).bound (F := F ∘ localMap z) I (C := C) (fun u hu =>
    hc ⟨_,(half_pos z.im_pos).trans_le (local_lower z hu)⟩ (ha.trans (local_lower z hu)))
  rw [disk_shadow h z,norm_neg,norm_mul,norm_mul,norm_div,norm_I,norm_ofNat,norm_pow,
    norm_real,Real.norm_eq_abs,abs_of_pos (half_pos z.im_pos),norm_mul,norm_conj] at hi
  change ‖G z‖ ≤ ε
  apply le_of_mul_le_mul_right _ (show 0 < (z.im/2)^(r+1)*M/2 by positivity)
  calc
    _ = 1/2 * (z.im/2)^(r+1) * (‖G z‖ * M) := by ring
    _ ≤ L := hi
    _ ≤ z.im/2 * (ε*M/2) := (div_le_iff₀ hp).mp hl
    _ ≤ (z.im/2)^(r+1) * (ε*M/2) := mul_le_mul_of_nonneg_right
      (le_self_pow₀ hy (by omega)) hp.le
    _ = _ := by ring

theorem remove_polar {K : IntermediateField ℚ ℂ} {f : ℍ → ℂ} (hp : Over K f) :
    ∃ P : ℂ → ℂ, Differentiable ℂ P ∧ IsBoundedAtImInfty (f - restrictH P) := by
  induction hp with
  | @bounded f hb =>
    exact ⟨fun _ => 0,differentiable_const _,by
      rwa [show restrictH (fun _ => 0) = 0 from rfl,sub_zero]⟩
  | @term t _ =>
    refine ⟨fun u => Complex.exp (-2 * Real.pi * I * t * u),by fun_prop,?_⟩
    rw [show restrictH (fun u => Complex.exp (-2 * Real.pi * I * t * u)) =
      exponential t from rfl,sub_self]
    exact const_boundedAtFilter _ 0
  | @add f g _ _ hf hg =>
    obtain ⟨P,hP,hb⟩ := hf
    obtain ⟨Q,hQ,hc⟩ := hg
    refine ⟨P+Q,hP.add hQ,?_⟩
    rw [show restrictH (P+Q) = restrictH P + restrictH Q from rfl,add_sub_add_comm]
    exact BoundedAtFilter.add hb hc
  | @smul a f _ _ hf =>
    obtain ⟨P,hP,hb⟩ := hf
    refine ⟨a • P,hP.const_smul a,?_⟩
    rw [show restrictH (a • P) = a • restrictH P from rfl,← smul_sub]
    exact BoundedAtFilter.smul a hb

theorem WithShadow.sub_entire (h : WithShadow r F G) {P : ℂ → ℂ} (hp : Differentiable ℂ P) :
    WithShadow r (F-P) G := by
  have hs (u : ℂ) : ContDiffAt ℝ ∞ P u :=
    (hp.analyticAt u).contDiffAt.restrict_scalars ℝ
  refine ⟨fun u hu => (h.smooth u hu).sub (hs u),h.holo,fun u hu => ?_⟩
  have he : db (F-P) u + db P u = db F u := by
    rw [db,← diff_add (F := F-P)
      (((h.smooth u hu).sub (hs u)).differentiableAt (by simp))
      ((hs u).differentiableAt (by simp)),sub_add_cancel]
  rw [db_holo (hp u),add_zero] at he
  rw [xi_db,he,← xi_db,h.shadow u hu]

theorem WithShadow.decay {K : IntermediateField ℚ ℂ} (h : WithShadow r F G)
    (hp : Over K (restrictH F)) : IsZeroAtImInfty (restrictH G) := by
  obtain ⟨P,hP,hb⟩ := remove_polar hp
  exact (h.sub_entire hP).decay_of_bounded hb

end Jet
end MockCoefficients
