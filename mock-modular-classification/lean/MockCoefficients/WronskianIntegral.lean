module

public import MockCoefficients.WronskianVertical
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Wronskian
open Finset Function
open scoped Classical

open Arcs Jet UpperHalfPlane
variable {B : ℝ} {f : ℂ → ℂ}

theorem rate_spare (B : ℝ) (z : ℍ) :
    rate (-B) z * (1+z.im) ≤ rate (-(B+1)) z := by
  have he : 1+z.im ≤ Real.exp (2*Real.pi*z.im) :=
    (by nlinarith [z.im_pos,Real.pi_gt_three] : 1+z.im ≤ 2*Real.pi*z.im+1).trans
      (Real.add_one_le_exp _)
  apply (mul_le_mul_of_nonneg_left he (show 0 ≤ rate (-B) z from (Real.exp_pos _).le)).trans_eq
  rw [rate,rate,← Real.exp_add]
  congr 1
  ring

theorem rate_ge (hb : 0 ≤ B) (z : ℍ) :
    1 ≤ rate (-B) z := by
  rw [rate,Real.one_le_exp_iff,neg_mul,neg_mul_neg]
  have := z.im_pos
  positivity

theorem strips_integral (hd : ∀ u ∈ upper, DifferentiableAt ℂ f u)
    (hb : 0 ≤ B) (h : OnStrips (-B) (restrictH (deriv f))) :
    OnStrips (-(B+1)) (restrictH f) := by
  intro R
  obtain ⟨C,A,hA⟩ := h R
  let U := max 1 A
  have hu : 0 < U := lt_of_lt_of_le one_pos (le_max_left _ _)
  let τ := point 0 U hu
  refine ⟨|C| * (|R|+1)+‖f τ‖,U,fun z hz hr => ?_⟩
  have he := vertical_estimate hd hb hu
    (fun u h' => hA u ((le_max_right 1 A).trans h')) z hz hr
  rw [add_mul]
  apply (norm_le_norm_sub_add (f z) (f τ)).trans
  apply add_le_add (he.trans _) (le_mul_of_one_le_right (norm_nonneg _) (rate_ge (by positivity) z))
  have ht : R+z.im ≤ (|R|+1)*(1+z.im) := by
    nlinarith [le_abs_self R,mul_nonneg (abs_nonneg R) z.im_pos.le]
  calc
    _ ≤ |C| * rate (-B) z * ((|R|+1)*(1+z.im)) := mul_le_mul_of_nonneg_left ht
      (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
    _ = |C| * (|R|+1)*(rate (-B) z * (1+z.im)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (rate_spare B z) (by positivity)

end Wronskian
end MockCoefficients
