module

public import MockCoefficients.Leading

@[expose] public section
noncomputable section
namespace MockCoefficients
open Function


namespace Arcs
open Complex Filter MeasureTheory Set
open UpperHalfPlane hiding I
open scoped Matrix Modular MatrixGroups ModularForm Topology Classical

open scoped Manifold

def cleared (H : ℂ → ℂ) (d : ℕ) (z : ℍ) : ℂ := Periodic.qParam 1 z ^ d * H z

def laurent (H : ℂ → ℂ) (d n : ℕ) :=
  (qExpansion 1 (cleared H d)).coeff (n+d)

theorem shift_q (w : ℂ) :
    Periodic.qParam 1 (w+1) = Periodic.qParam 1 w := by
  simp only [Periodic.qParam,ofReal_one,div_one,mul_add,mul_one,
    Complex.exp_add,Complex.exp_two_pi_mul_I]

variable {H : ℂ → ℂ} {d : ℕ}

theorem horizontal_period (h : Periodic (cleared H d ∘ ofComplex) (↑(1:ℝ) : ℂ))
    (n : ℕ) {y : ℝ} (hy : 0 < y) :
    Periodic (fun x => 1 / Periodic.qParam 1 ((x:ℝ) + (y:ℂ)*I) ^ (n+d) *
      cleared H d (point x y hy)) 1 := by
  intro x
  have ht := h ((x:ℂ) + (y:ℂ) * I)
  simp only [comp_apply,ofReal_one] at ht
  rw [show (x:ℂ) + y * I + 1 = ↑(x+1:ℝ) + ↑y * I by push_cast; ring,
    ofComplex_apply_of_im_pos (by simpa using hy),
    ofComplex_apply_of_im_pos (by simpa using hy)] at ht
  change cleared H d (point (x+1) y hy) = cleared H d (point x y hy) at ht
  dsimp only
  rw [ht,show ↑(x+1:ℝ) + (y:ℂ)*I = (x:ℂ) + y * I + 1 by push_cast; ring,shift_q]

theorem q_identity (H : ℂ → ℂ) (d n : ℕ) (x y : ℝ) (hy : 0 < y) :
    (Real.exp (-2 * Real.pi * n * y):ℂ) *
      (1 / Periodic.qParam 1 ((x:ℂ) + y * I) ^ (n+d) * cleared H d (point x y hy)) =
    line H y x * Complex.exp (freqArg n x) := by
  have he : (Real.exp (-2 * Real.pi * n * y):ℂ) =
      Periodic.qParam 1 ((x:ℂ) + y * I) ^ n * Complex.exp (freqArg n x) := by
    rw [ofReal_exp,Periodic.qParam,← Complex.exp_nat_mul,← Complex.exp_add]
    congr 1
    unfold freqArg
    push_cast
    ring_nf
    simp [I_sq]
  rw [he,cleared,point,coe_mk,line,pow_add]
  field_simp [Periodic.qParam_ne_zero]

theorem fourier_laurent (h : Periodic (cleared H d ∘ ofComplex) (↑(1:ℝ) : ℂ))
    (hh : MDiff (cleared H d)) (hb : IsBoundedAtImInfty (cleared H d)) (l : ℝ) :
    Fourier H (laurent H d) l := by
  intro n _ y hy
  have ht := (horizontal_period h n hy).intervalIntegral_add_eq l 0
  rw [zero_add,intervalIntegral.integral_of_le (by linarith)] at ht
  have hc := qExpansion_coeff_eq_intervalIntegral (by norm_num : (0:ℝ) < 1) h hh hb (n+d) hy
  rw [ofReal_one,div_one,one_mul] at hc
  rw [laurent,hc]
  erw [← ht]
  rw [integral_Icc_eq_integral_Ioc,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x => (q_identity H d n x y hy).symm)

end Arcs

end MockCoefficients
