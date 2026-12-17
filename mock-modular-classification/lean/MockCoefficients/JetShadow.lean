module

public import MockCoefficients.IndexTwo

public import MockCoefficients.JetIteration
public import Mathlib.Analysis.Calculus.FDeriv.Pow

@[expose] public section
noncomputable section
namespace MockCoefficients
open Finset Function


namespace Jet
open Complex Projection Filter
open scoped ComplexConjugate Topology ContDiff Classical

variable {F G : ℂ → ℂ} {z : ℂ}

theorem diff_pow (h : DifferentiableAt ℝ F z) (e : ℂ) (n : ℕ) :
    diff e (fun u => (F u)^n) z = n * F z ^ (n-1) * diff e F z := by
  rw [diff,(h.hasFDerivAt.pow n).fderiv,diff]
  simp only [_root_.smul_apply,smul_eq_mul,nsmul_eq_mul]
  ring

def delta (u : ℂ) := u - conj u

theorem delta_eq (z : ℂ) : delta z = (2*I)*z.im := by
  apply Complex.ext <;> simp [delta]
  ring

theorem deriv_delta (z : ℂ) :
    HasFDerivAt delta (ContinuousLinearMap.id ℝ ℂ - (conjCLE : ℂ →L[ℝ] ℂ)) z :=
  (hasFDerivAt_id z).sub conjCLE.hasFDerivAt

theorem dz_delta (z : ℂ) : dz delta z = 1 := by
  rw [dz,diff,(deriv_delta z).fderiv]
  simp
  ring_nf
  simp [I_sq]

attribute [local instance 2000] MockCoefficients.numeralTwo in
def amp (r : ℕ) := I / 2 / (2*I)^r

theorem db_shadow {r : ℕ} (hz : 0 < z.im) (h : xi r F z = G z) :
    db F z = amp r * (delta z ^ r * conj (G z)) := by
  have hn : (z.im:ℂ) ≠ 0 := by exact_mod_cast hz.ne'
  rw [← h,xi,map_mul,map_mul,conj_I,map_inv₀,map_pow,conj_ofReal,starRingEnd_self_apply,
    delta_eq,mul_pow,amp,db,diff,anti]
  field_simp
  ring_nf
  simp [I_sq]

def factor (G : ℂ → ℂ) (r : ℕ) (u : ℂ) := delta u ^ r * conj (G u)

theorem factor_diff (h : DifferentiableAt ℂ G z) (r : ℕ) :
    DifferentiableAt ℝ (factor G r) z :=
  ((deriv_delta z).differentiableAt.pow r).mul
    (conjCLE.differentiableAt.comp z (h.restrictScalars ℝ))

theorem dz_factor (h : DifferentiableAt ℂ G z) (r : ℕ) :
    dz (factor G r) z = r * factor G (r-1) z := by
  have hc : DifferentiableAt ℝ (fun u => conj (G u)) z :=
    conjCLE.differentiableAt.comp z (h.restrictScalars ℝ)
  have hd := (deriv_delta z).differentiableAt
  unfold factor
  rw [dz,diff_mul (show DifferentiableAt ℝ (fun u => delta u ^ r) z from hd.pow r) hc,
    diff_pow hd]
  have hd₁ := dz_delta z
  have hd₂ := dz_conj h
  unfold dz at hd₁ hd₂
  rw [hd₁,hd₂]
  ring

end Jet

end MockCoefficients
