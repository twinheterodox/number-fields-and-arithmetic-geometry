module

public import MockCoefficients.PoleLemma

@[expose] public section
noncomputable section
namespace MockCoefficients
open Function


namespace Arcs
open Complex Filter MeasureTheory Set
open UpperHalfPlane hiding I
open scoped Matrix Modular MatrixGroups ModularForm Topology Classical

open scoped Manifold

def clear (w : ℝ) (d : ℕ) (f : ℍ → ℂ) (z : ℍ) := Periodic.qParam w z ^ d * f z

structure Expansion (w : ℝ) (d : ℕ) (f : ℍ → ℂ) : Prop where
  width : 0 < w
  per : Periodic (clear w d f ∘ ofComplex) (w : ℂ)
  hol : MDiff (clear w d f)
  bdd : IsBoundedAtImInfty (clear w d f)

def entry (w : ℝ) (d : ℕ) (f : ℍ → ℂ) (n : ℕ) := (qExpansion w (clear w d f)).coeff n

variable {w : ℝ} {d n : ℕ} {f : ℍ → ℂ}

theorem Expansion.analytic (h : Expansion w d f) :
    AnalyticAt ℂ (cuspFunction w (clear w d f)) 0 :=
  analyticAt_cuspFunction_zero h.width h.per h.hol h.bdd

theorem Expansion.meromorphic (h : Expansion w d f) : AtCuspMeromorphic f := by
  refine ⟨w,h.width,fun q => cuspFunction w (clear w d f) q / q ^ d,
    h.analytic.meromorphicAt.div ((analyticAt_id.pow d).meromorphicAt),?_⟩
  filter_upwards with z
  have he := eq_cuspFunction z h.width.ne' h.per
  rw [he,clear]
  field_simp [Periodic.qParam_ne_zero]

theorem Expansion.pole (h : Expansion w d f) (hn : n < d) (he : entry w d f n ≠ 0) :
    ¬ IsBoundedAtImInfty f := by
  intro hb
  obtain ⟨M,A,hm⟩ := isBoundedAtImInfty_iff.mp hb
  have hw := h.width
  have ht : Tendsto (fun z : ℍ => ‖Periodic.qParam w z‖ ^ (d-n) * M) atImInfty (𝓝 0) := by
    simpa [zero_pow (by omega : d-n ≠ 0)] using
      (((qParam_tendsto_atImInfty hw).norm.pow (d-n)).mul_const M)
  apply (norm_pos_iff.mpr he).not_ge
  apply ge_of_tendsto ht
  have hev : ∀ᶠ z in atImInfty, A ≤ z.im := (atImInfty_mem _).mpr ⟨A,fun _ hz => hz⟩
  filter_upwards [hev] with z hz
  rw [entry,qExpansion_coeff_eq_intervalIntegral hw h.per h.hol h.bdd n z.im_pos,
    norm_mul,norm_div,norm_one,norm_real,Real.norm_eq_abs,abs_of_pos hw]
  refine le_trans (mul_le_mul_of_nonneg_left
    (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := ‖Periodic.qParam w z‖ ^ (d-n) * M) ?_) (by positivity)) ?_
  swap
  · rw [sub_zero,abs_of_pos hw]
    exact le_of_eq (by field_simp)
  intro x _
  let u := point x z.im z.im_pos
  change ‖1 / Periodic.qParam w u ^ n * (Periodic.qParam w u ^ d * f u)‖ ≤ _
  rw [one_div,← mul_assoc,mul_comm ( _⁻¹),← pow_sub₀ _ (Periodic.qParam_ne_zero _) hn.le,
    norm_mul,norm_pow,Periodic.norm_qParam,Periodic.norm_qParam]
  have hu : (u:ℂ).im = z.im := point_im _ _ _
  rw [hu]
  exact mul_le_mul_of_nonneg_left (hm u (by simpa [u] using hz)) (by positivity)

end Arcs

end MockCoefficients
