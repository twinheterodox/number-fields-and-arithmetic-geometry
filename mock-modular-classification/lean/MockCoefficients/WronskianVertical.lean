module

public import MockCoefficients.WronskianSlow
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Wronskian
open Finset Function
open scoped Classical

open Arcs Jet UpperHalfPlane
variable {B : ℝ} {f : ℂ → ℂ}

def rectangle (R A T : ℝ) :=
  ({z : ℂ | -R ≤ z.re} ∩ {z : ℂ | z.re ≤ R}) ∩
    ({z : ℂ | A ≤ z.im} ∩ {z : ℂ | z.im ≤ T})

theorem convex_rectangle (R A T : ℝ) : Convex ℝ (rectangle R A T) :=
  ((convex_halfSpace_re_ge _).inter (convex_halfSpace_re_le _)).inter
    ((convex_halfSpace_im_ge _).inter (convex_halfSpace_im_le _))

theorem rate_mono (hb : 0 ≤ B) {u z : ℍ} (h : u.im ≤ z.im) :
    rate (-B) u ≤ rate (-B) z := by
  rw [rate,rate,Real.exp_le_exp]
  apply mul_le_mul_of_nonneg_left h
  rw [neg_mul,neg_mul_neg]
  positivity

theorem vertical_estimate (hd : ∀ u ∈ upper, DifferentiableAt ℂ f u)
    (hb : 0 ≤ B) {C A R : ℝ} (ha : 0 < A)
    (h : ∀ u : ℍ, A ≤ u.im → |u.re| ≤ R → ‖deriv f u‖ ≤ C * rate (-B) u)
    (z : ℍ) (hz : A ≤ z.im) (hr : |z.re| ≤ R) :
    ‖f z - f (point 0 A ha)‖ ≤ |C| * rate (-B) z * (R+z.im) := by
  let τ := point 0 A ha
  have ht : (τ:ℂ).re = 0 := by simp [τ,point]
  have hi : (τ:ℂ).im = A := point_im _ _ _
  have hr' : 0 ≤ R := (abs_nonneg _).trans hr
  have ht' : (τ:ℂ) ∈ rectangle R A z.im :=
    ⟨abs_le.mp (show |(τ:ℂ).re| ≤ R by rw [ht,abs_zero]; exact hr'),hi.ge,hi.le.trans hz⟩
  have hz' : (z:ℂ) ∈ rectangle R A z.im := ⟨abs_le.mp hr,hz,le_refl z.im⟩
  have hu (u : ℂ) (h : u ∈ rectangle R A z.im) : u ∈ upper := ha.trans_le h.2.1
  have he (u : ℂ) (h' : u ∈ rectangle R A z.im) :
      ‖deriv f u‖ ≤ |C| * rate (-B) z := by
    let v : ℍ := ⟨u,hu u h'⟩
    apply (h v h'.2.1 (abs_le.mpr h'.1)).trans
    exact mul_le_mul (le_abs_self _) (rate_mono hb h'.2.2) (Real.exp_pos _).le (abs_nonneg _)
  apply ((convex_rectangle R A z.im).norm_image_sub_le_of_norm_deriv_le
    (fun u h' => hd u (hu u h')) he ht' hz').trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re,Complex.sub_im,ht,hi,sub_zero,
    abs_of_nonneg (sub_nonneg.mpr (show A ≤ (z:ℂ).im from hz))]
  exact add_le_add hr (sub_le_self _ ha.le)

end Wronskian
end MockCoefficients
