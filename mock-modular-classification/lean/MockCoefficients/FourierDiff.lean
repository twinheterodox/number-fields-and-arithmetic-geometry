module

public import MockCoefficients.ModularBol
public import Mathlib.Analysis.Calculus.SmoothSeries

@[expose] public section
noncomputable section
namespace MockCoefficients
open Finset Function

namespace Jet
open Complex Projection Filter Arcs
open UpperHalfPlane hiding I
open scoped ComplexConjugate Topology ContDiff Classical Matrix MatrixGroups Modular ModularForm

structure QSeries (w : ℝ) (F : ℂ → ℂ) (a : ℕ → ℂ) : Prop where
  pos : 0 < w
  sum : ∀ z ∈ upper, HasSum (fun n => a n * Periodic.qParam w z ^ n) (F z)

variable {w : ℝ} {F : ℂ → ℂ} {a : ℕ → ℂ} {z : ℂ}

def frequency (w : ℝ) (n : ℕ) : ℂ := scale / w * n

theorem mode_deriv (w : ℝ) (n : ℕ) (z : ℂ) :
    HasDerivAt (fun u => Periodic.qParam w u ^ n)
      (frequency w n * Periodic.qParam w z ^ n) z := by
  have he : (fun u => Periodic.qParam w u ^ n) =
      fun u => exp (frequency w n * u) := by
    funext u
    rw [Periodic.qParam,← exp_nat_mul]
    unfold frequency scale
    congr 1
    ring
  rw [he,show Periodic.qParam w z ^ n = _ from congrFun he z,mul_comm]
  simpa only [mul_one] using (((hasDerivAt_id' z).const_mul (frequency w n)).cexp)

/-- The extra factor of n is summable since half the available height
can be reserved for geometric decay. -/
theorem QSeries.weighted (h : QSeries w F a) (hz : z ∈ upper) :
    Summable (fun n => (frequency w n * a n) * Periodic.qParam w z ^ n) := by
  have hh : z/2 ∈ upper := by
    change 0 < (z/2).im
    simpa using (show 0 < z.im from hz)
  have hs := (h.sum _ hh).summable.norm
  have hg := summable_pow_mul_geometric_of_norm_lt_one 1
    (Periodic.norm_qParam_lt_one h.pos (show 0 < (z/2).im from hh))
  have he : Periodic.qParam w z = Periodic.qParam w (z/2) * Periodic.qParam w (z/2) := by
    simp only [Periodic.qParam,← exp_add]
    congr 1
    ring
  refine ((hs.mul_tendsto_const hg.tendsto_cofinite_zero).mul_left (scale / w)).congr ?_
  intro n
  rw [he,mul_pow,frequency,pow_one]
  ring

theorem QSeries.hasDeriv (h : QSeries w F a) (hz : z ∈ upper) :
    HasDerivAt F (∑' n, (frequency w n * a n) * Periodic.qParam w z ^ n) z := by
  let s := {u : ℂ | (z/2).im < u.im}
  have hh : z/2 ∈ upper := by
    change 0 < (z/2).im
    simpa using (show 0 < z.im from hz)
  have hs : z ∈ s := by
    change (z/2).im < z.im
    simpa using (show 0 < z.im from hz)
  have hd (n : ℕ) (u : ℂ) (_ : u ∈ s) :
      HasDerivAt (fun v => a n * Periodic.qParam w v ^ n)
        (frequency w n * a n * Periodic.qParam w u ^ n) u := by
    rw [mul_assoc,mul_left_comm]
    exact (mode_deriv w n u).const_mul _
  have hb (n : ℕ) (u : ℂ) (hu : u ∈ s) :
      ‖frequency w n * a n * Periodic.qParam w u ^ n‖ ≤
      ‖frequency w n * a n * Periodic.qParam w (z/2) ^ n‖ := by
    have hq : ‖Periodic.qParam w u‖ < ‖Periodic.qParam w (z/2)‖ := by
      rw [Periodic.norm_qParam w (z/2)]
      exact (Periodic.norm_qParam_lt_iff h.pos _ _).mpr hu
    rw [norm_mul,norm_mul (frequency w n * a n),norm_pow,norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hq.le _) (norm_nonneg _)
  have ht := hasDerivAt_tsum_of_isPreconnected (h.weighted hh).norm
    (show IsOpen s from isOpen_lt continuous_const continuous_im)
    (convex_halfSpace_im_gt _).isPreconnected hd hb hs (h.sum _ hz).summable hs
  exact ht.congr_of_eventuallyEq ((upper_open.eventually_mem hz).mono fun u hu =>
    (h.sum u hu).tsum_eq.symm)

theorem QSeries.holo (h : QSeries w F a) (hz : z ∈ upper) : DifferentiableAt ℂ F z :=
  (h.hasDeriv hz).differentiableAt

theorem QSeries.derivative (h : QSeries w F a) :
    QSeries w (dz F) (fun n => frequency w n * a n) := by
  refine ⟨h.pos,fun z hz => ?_⟩
  rw [dz_holo (h.holo hz),(h.hasDeriv hz).deriv]
  exact (h.weighted hz).hasSum

end Jet

end MockCoefficients
