module

public import MockCoefficients.FrameRows
public import MockCoefficients.FrameLog

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace FrameSpan
open Finset Function
open scoped Classical

open Minors Monodromy PowerSeries
variable {K : Type} [Field K] {v : (PowerSeries (IntegralPart K))ˣ}

theorem map_theta (σ : K →+* ℂ) :
    PowerSeries.map σ (thetaSeries K) = thetaSeries ℂ := by
  ext n
  simp only [thetaSeries,coeff_map,coeff_mk,map_natCast]

theorem map_signed (σ : K →+* ℂ) :
    PowerSeries.map σ (signedSeries K) = signedSeries ℂ := by
  ext n
  simp only [signedSeries,coeff_map,coeff_mk,map_natCast,map_pow,map_mul,map_neg,map_one]

theorem map_numerator (σ : K →+* ℂ) :
    PowerSeries.map σ (numerator K) = numerator ℂ := by
  rw [numerator,numerator,map_scale,map_inv₀,map_ofNat,map_sub,map_pow,map_pow,
    map_theta,map_signed]

def P := thetaSeries ℂ ^ 4
def Q := numerator ℂ

theorem map_coord (σ : K →+* ℂ)
    (hv : X * PowerSeries.map (forgetIntegral K) v.val * thetaSeries K ^ 4 = numerator K) :
    X * (send (embed σ) v).val * P = Q := by
  have hh := congrArg (PowerSeries.map σ) hv
  rw [map_mul,map_mul,map_X,map_pow,map_theta,map_numerator,← RingHom.comp_apply,
    ← PowerSeries.map_comp] at hh
  exact hh

theorem P_ne : P ≠ 0 := by
  have he : constantCoeff P = 1 := by rw [P,map_pow,(theta_constant _).1,one_pow]
  exact fun h => one_ne_zero (he.symm.trans (by rw [h,map_zero]))

theorem Q_ne : Q ≠ 0 := by
  have he : coeff 1 Q = 1 := (numerator_leading _).2
  exact fun h => one_ne_zero (he.symm.trans (by rw [h,map_zero]))

theorem wr_ne {v : (PowerSeries ℂ)ˣ} (hv : X * v.val * P = Q) : wr P Q ≠ 0 := by
  rw [log_factor hv]
  exact mul_ne_zero (mul_ne_zero Q_ne P_ne) (logarithm_unit v).ne_zero

end FrameSpan
end MockCoefficients
