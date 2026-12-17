module

public import MockCoefficients.FourierAt
public import MockCoefficients.FourierPrimitive

@[expose] public section
noncomputable section
namespace MockCoefficients
open Finset Function

namespace Jet
open Complex Projection Filter Arcs
open UpperHalfPlane hiding I
open scoped ComplexConjugate Topology ContDiff Classical Matrix MatrixGroups Modular ModularForm

open Asymptotics
variable {w : ℝ} {G : ℂ → ℂ} {a : ℕ → ℂ} {z c : ℂ}

theorem db_delta (z : ℂ) : db delta z = -1 := by
  rw [db,diff,(deriv_delta z).fderiv]
  simp
  ring_nf
  simp [I_sq]

theorem db_conj (h : HasDerivAt G c z) :
    db (fun u => conj (G u)) z = conj c := by
  have hh := conjCLE.hasFDerivAt.comp z (h.hasFDerivAt.restrictScalars ℝ)
  unfold db diff
  erw [hh.fderiv]
  simp
  ring_nf
  simp [I_sq]
  ring

theorem db_factor (h : HasDerivAt G c z) (r : ℕ) :
    db (factor G r) z = delta z ^ r * conj c - r * factor G (r-1) z := by
  have hc : DifferentiableAt ℝ (fun u => conj (G u)) z :=
    conjCLE.differentiableAt.comp z (h.differentiableAt.restrictScalars ℝ)
  have hd := (deriv_delta z).differentiableAt
  have h₁ := db_delta z
  have h₂ := db_conj h
  unfold db at h₁ h₂
  unfold factor db
  rw [diff_mul (show DifferentiableAt ℝ (fun u => delta u ^ r) z from hd.pow r) hc,
    diff_pow hd,h₁,h₂]
  ring

theorem QSeries.smooth (h : QSeries w G a) (hz : z ∈ upper) :
    ContDiffAt ℝ ∞ G z := by
  have hh : DifferentiableOn ℂ G upper :=
    fun _ hu => (h.holo hu).differentiableWithinAt
  exact (hh.analyticAt (upper_open.mem_nhds hz)).contDiffAt.restrict_scalars ℝ

theorem QSeries.smooth_factor (h : QSeries w G a) (hz : z ∈ upper) (r : ℕ) :
    ContDiffAt ℝ ∞ (factor G r) z := by
  have hd : ContDiffAt ℝ ∞ delta z :=
    contDiffAt_id.sub conjCLE.contDiff.contDiffAt
  exact (hd.pow r).mul (conjCLE.contDiff.contDiffAt.comp z (h.smooth hz))

theorem QSeries.factor_iter (h : QSeries w G a) (hz : z ∈ upper) (r j : ℕ) :
    dz^[j] (factor G r) z = r.descFactorial j * factor G (r-j) z := by
  induction j generalizing z with
  | zero => simp
  | succ j ih =>
    have he : dz^[j] (factor G r) =ᶠ[𝓝 z] (fun u =>
        (r.descFactorial j:ℂ) * factor G (r-j) u) :=
      (upper_open.eventually_mem hz).mono fun _ hu => ih hu
    have hh := h.holo hz
    have hd := dz_factor hh (r-j)
    unfold dz at hd
    rw [iterate_succ_apply']
    refine (diff_congr he (-I)).trans ?_
    rw [diff_const_mul (factor_diff hh _) _ _,hd,
      Nat.descFactorial_succ,Nat.cast_mul,Nat.sub_sub]
    ring

theorem QSeries.decay (h : QSeries w G a) (ha : a 0 = 0) :
    restrictH G =O[atImInfty] fun u => Real.exp (-2 * Real.pi * u.im / w) := by
  have ht := tendsto_atImInfty_of_hasSum_qExpansion h.pos h.atH
  rw [ha] at ht
  exact IsZeroAtImInfty.exp_decay_atImInfty ht h.pos
    (restrict_period (fun _ hz => h.period hz)) (restrict_holo (fun _ hz => h.holo hz)) h.bound

theorem QSeries.factor_zero (h : QSeries w G a) (ha : a 0 = 0) (r : ℕ) :
    Tendsto (restrictH (factor G r)) atImInfty (𝓝 0) := by
  have hd : (fun u : ℍ => delta u) =O[atImInfty] fun u => u.im := by
    apply IsBigO.of_bound 2
    filter_upwards with u
    rw [delta_eq,norm_mul,norm_mul,norm_I,mul_one,norm_real]
    norm_num
  have hc : (fun u : ℍ => conj (G u)) =O[atImInfty] restrictH G :=
    IsBigO.of_bound' (.of_forall fun u => by simp [restrictH])
  apply ((hd.pow r).mul (hc.trans (h.decay ha))).trans_tendsto
  have hw := h.pos
  have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (r:ℝ)
    (2*Real.pi/w) (by positivity)
  refine (ht.comp (show Tendsto UpperHalfPlane.im atImInfty atTop from tendsto_comap)).congr' ?_
  filter_upwards with u
  simp only [comp_apply,Real.rpow_natCast]
  congr 2
  ring

end Jet

end MockCoefficients
