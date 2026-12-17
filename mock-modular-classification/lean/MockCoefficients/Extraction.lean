module

public import MockCoefficients.Height

@[expose] public section
noncomputable section
namespace MockCoefficients
open Finset Function


namespace Arcs
open Complex Filter MeasureTheory Set
open scoped Topology

def line (H : ℂ → ℂ) (y x : ℝ) := H (↑x + ↑y * I)
def Horizontal (H : ℂ → ℂ) := ∀ y : ℝ, 0 < y → Continuous (line H y)

def Fourier (H : ℂ → ℂ) (a : ℕ → ℂ) (l : ℝ) :=
  ∀ n : ℕ, 0 < n → ∀ y : ℝ, 0 < y →
    (∫ x in Icc l (l+1), line H y x * Complex.exp (freqArg n x)) =
      (Real.exp (-2 * Real.pi * n * y) : ℂ) * a n

variable {H : ℂ → ℂ} {a : ℕ → ℂ} {s b l : ℝ} {k n : ℕ}

theorem wave_factor (k n : ℕ) (b s : ℝ) (H : ℂ → ℂ) (x : ℝ) :
    wave k n b s H x = (((s:ℂ)^2)^k * Complex.exp (-(b:ℂ) / s^2)) *
      (line H (s^2) x * Complex.exp (freqArg n x)) := by
  rw [wave,line,Complex.exp_add,ofReal_pow]
  ring

theorem wave_cont (h : Horizontal H) (hs : 0 < s) (k n : ℕ) (b : ℝ) :
    Continuous (wave k n b s H) := by
  simp_rw [show wave k n b s H = fun x => _ from funext (wave_factor k n b s H)]
  exact continuous_const.mul ((h _ (sq_pos_of_pos hs)).mul (by unfold freqArg; fun_prop))

theorem amplitude_cont (h : Horizontal H) (hs : 0 < s) (k : ℕ) (b α : ℝ) :
    Continuous (amplitude k b α s H) := by
  have he : amplitude k b α s H = fun u =>
      line H (s^2) (α+s^3*u) * ((s:ℂ)^2 * (((s*u:ℝ):ℂ) + I))^k *
        Complex.exp (-I * (b:ℂ) / ((s:ℂ)^2 * (((s*u:ℝ):ℂ) + I))) := by
    funext u
    unfold amplitude line
    push_cast
    congr 3
    ring
  rw [he]
  refine ((Continuous.comp (h _ (sq_pos_of_pos hs)) (by fun_prop)).mul (by fun_prop)).mul ?_
  exact Continuous.cexp (Continuous.div continuous_const (by fun_prop)
    fun _ => mul_ne_zero (pow_ne_zero _ (ofReal_ne_zero.mpr hs.ne')) (shifted_ne _))

def scale (k n : ℕ) (b s : ℝ) : ℂ := ((s:ℂ)^3)⁻¹ *
  ((((s:ℂ)^2)^k * Complex.exp (-(b:ℂ) / s^2)) * (Real.exp (-2 * Real.pi * n * s^2) : ℂ))

theorem extract (h : Fourier H a l) (hn : 0 < n) (hs : 0 < s) :
    scale k n b s * a n = ((s:ℂ)^3)⁻¹ * (∫ x in Icc l (l+1), wave k n b s H x) := by
  simp_rw [wave_factor]
  rw [integral_const_mul,h n hn _ (sq_pos_of_pos hs),scale]
  ring

theorem norm_wave (k n : ℕ) (b s : ℝ) (H : ℂ → ℂ) (x : ℝ) :
    ‖wave k n b s H x‖ = (s^2)^k * Real.exp (-(b/s^2)) * ‖line H (s^2) x‖ := by
  have ht : ‖Complex.exp (freqArg n x)‖ = 1 := by
    rw [show freqArg n x = ((-2 * Real.pi * n * x:ℝ):ℂ) * I by
      unfold freqArg; push_cast; ring]
    exact norm_exp_ofReal_mul_I _
  rw [wave_factor,norm_mul,norm_mul,norm_mul,ht,mul_one,
    show -(b:ℂ) / (s:ℂ)^2 = (↑(-(b/s^2)):ℂ) by push_cast; ring,
    norm_exp_ofReal,norm_pow,← ofReal_pow,norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]

end Arcs

end MockCoefficients
