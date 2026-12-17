module

public import MockCoefficients.FourierDiff

@[expose] public section
noncomputable section
namespace MockCoefficients
open Finset Function

namespace Jet
open Complex Projection Filter Arcs
open UpperHalfPlane hiding I
open scoped ComplexConjugate Topology ContDiff Classical Matrix MatrixGroups Modular ModularForm

variable {w : ℝ} {G : ℂ → ℂ} {a : ℕ → ℂ} {z : ℂ}

def integralCoeff (w : ℝ) (a : ℕ → ℂ) (n : ℕ) := a n / frequency w n

def primitive (w : ℝ) (a : ℕ → ℂ) (z : ℂ) :=
  ∑' n, integralCoeff w a n * Periodic.qParam w z ^ n

theorem integral_zero (w : ℝ) (a : ℕ → ℂ) : integralCoeff w a 0 = 0 := by
  simp [integralCoeff,frequency]

theorem integral_mul (hw : 0 < w) (ha : a 0 = 0) (n : ℕ) :
    frequency w n * integralCoeff w a n = a n := by
  by_cases hn : n = 0
  · rw [hn,integral_zero,ha,mul_zero]
  have hc : frequency w n ≠ 0 :=
    mul_ne_zero (div_ne_zero scale_ne (ofReal_ne_zero.mpr hw.ne')) (by exact_mod_cast hn)
  exact mul_div_cancel₀ _ hc

theorem QSeries.primitive (h : QSeries w G a) :
    QSeries w (Jet.primitive w a) (integralCoeff w a) := by
  refine ⟨h.pos,fun z hz => Summable.hasSum ?_⟩
  have hb := (h.sum z hz).summable.norm.mul_right ‖(scale / w)⁻¹‖
  refine Summable.of_norm_bounded hb fun n => ?_
  by_cases hn : n = 0
  · rw [hn,integral_zero,zero_mul,norm_zero]
    positivity
  have hi : ‖(n:ℂ)‖⁻¹ ≤ 1 := by
    rw [Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
  rw [integralCoeff,frequency,div_eq_mul_inv,norm_mul,norm_mul,norm_inv,norm_mul,
    mul_inv,norm_mul,norm_inv]
  calc
    _ ≤ ‖a n‖ * (‖scale / w‖⁻¹ * 1) * ‖Periodic.qParam w z ^ n‖ := by gcongr
    _ = _ := by ring

theorem QSeries.primitive_deriv (h : QSeries w G a) (ha : a 0 = 0) (hz : z ∈ upper) :
    HasDerivAt (Jet.primitive w a) (G z) z := by
  have hd := h.primitive.hasDeriv hz
  simpa only [integral_mul h.pos ha,(h.sum z hz).tsum_eq] using hd

end Jet

end MockCoefficients
