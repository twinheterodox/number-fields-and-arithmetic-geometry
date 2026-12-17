module

public import MockCoefficients.Harmonic
public import Mathlib.Analysis.Calculus.DerivativeTest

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

open scoped InnerProductSpace

theorem second_nonpos {f : ℝ → ℝ} (hm : IsLocalMax f 0) (hc : ContinuousAt f 0) :
    deriv (deriv f) 0 ≤ 0 := by
  by_contra! h
  have hi := isLocalMin_of_deriv_deriv_pos h hm.deriv_eq_zero hc
  have he : f =ᶠ[𝓝 0] fun _ => f 0 := (hm.and hi).mono fun _ ht => le_antisymm ht.1 ht.2
  have hd : deriv (deriv f) 0 = 0 := by
    rw [he.deriv.deriv_eq]
    simp
  exact h.ne' hd

def velocity (F : ℂ → ℂ) (v z : ℂ) := fderiv ℝ F z v
def acceleration (F : ℂ → ℂ) (v z : ℂ) := fderiv ℝ (fderiv ℝ F) z v v
def line (z v : ℂ) (t : ℝ) := z + t • v

theorem line_deriv (z v : ℂ) (t : ℝ) : HasDerivAt (line z v) v t := by
  have hd := (((hasDerivAt_id' t).smul_const v).const_add z)
  rw [one_smul] at hd
  exact hd

theorem velocity_deriv (v : ℂ) (h : ContDiffAt ℝ ∞ F z) :
    HasDerivAt (velocity F v ∘ line z v) (acceleration F v z) 0 := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ F) z := h.fderiv_right (by simp)
  have hh := (hd.differentiableAt (by simp)).hasFDerivAt.clm_apply
    (hasFDerivAt_const v z (𝕜 := ℝ))
  have hz : line z v 0 = z := by simp [line]
  have hu := line_deriv z v 0
  have he := (show HasFDerivAt (velocity F v) _ (line z v 0) by rw [hz]; exact hh).comp_hasDerivAt 0 hu
  simpa [acceleration] using he

theorem peak_estimate (v : ℂ) (h : ∀ u ∈ upper, ContDiffAt ℝ ∞ F u) (hz : z ∈ upper)
    (r : ℕ) (C : ℝ) (hc : ‖F z‖^2 = C * z.im^r)
    (hb : ∀ u ∈ upper, ‖F u‖^2 ≤ C * u.im^r) :
    2 * ⟪F z, velocity F v z⟫_ℝ = C * (r * z.im^(r-1) * v.im) ∧
    2 * (⟪F z, acceleration F v z⟫_ℝ + ‖velocity F v z‖^2) ≤
      C * (r * ((↑(r-1):ℝ) * z.im^(r-1-1) * v.im) * v.im) := by
  let Y : ℝ → ℝ := fun t => z.im + t * v.im
  have hy (t : ℝ) : HasDerivAt Y v.im t := by
    simpa [Y] using (((hasDerivAt_id' t).mul_const v.im).const_add z.im)
  let f : ℝ → ℝ := fun t => ‖F (line z v t)‖^2 - C * (Y t)^r
  let g : ℝ → ℝ := fun t => 2 * ⟪F (line z v t), velocity F v (line z v t)⟫_ℝ -
    C * (r * (Y t)^(r-1) * v.im)
  have hz0 : line z v 0 = z := by simp [line]
  have hv : ∀ᶠ t in 𝓝 0, line z v t ∈ upper :=
    ((line_deriv z v 0).continuousAt.eventually (upper_open.eventually_mem (hz0.symm ▸ hz)))
  have hm : IsLocalMax f 0 := by
    filter_upwards [hv] with t ht
    have hh : (line z v t).im = Y t := by simp [line,Y]
    change f t ≤ f 0
    simp only [f,hz0,hc,show Y 0 = z.im by simp [Y],sub_self,sub_nonpos]
    rw [← hh]
    exact hb _ ht
  have hd (t) (ht : line z v t ∈ upper) :
      HasDerivAt (F ∘ line z v) (velocity F v (line z v t)) t :=
    ((h _ ht).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (line_deriv z v t)
  have hf (t) (ht : line z v t ∈ upper) : HasDerivAt f (g t) t :=
    (hd t ht).norm_sq.sub (((hy t).pow r).const_mul C)
  have heg : deriv f =ᶠ[𝓝 0] g := hv.mono fun t ht => (hf t ht).deriv
  have he := heg.eq_of_nhds.symm.trans hm.deriv_eq_zero
  have hh := second_nonpos hm (hf 0 hv.self_of_nhds).continuousAt
  have hg := (((hd 0 hv.self_of_nhds).inner ℝ (velocity_deriv v (h _ hz))).const_mul 2).sub
    (((((hy 0).pow (r-1)).const_mul (r:ℝ)).mul_const v.im).const_mul C)
  change HasDerivAt g _ 0 at hg
  rw [heg.deriv_eq,hg.deriv] at hh
  simp only [comp_apply,g,hz0,show Y 0 = z.im by simp [Y],real_inner_self_eq_norm_sq] at he hh
  exact ⟨sub_eq_zero.mp he,sub_nonpos.mp hh⟩

end Jet
end MockCoefficients
