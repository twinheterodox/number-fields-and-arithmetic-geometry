module

public import MockCoefficients.Wirtinger

@[expose] public section
noncomputable section
namespace MockCoefficients
open Finset Function


namespace Jet
open Complex Projection Filter
open scoped ComplexConjugate Topology ContDiff Classical

variable {F G : ℂ → ℂ} {z : ℂ}

theorem iter_smooth (h : ContDiffAt ℝ ∞ F z) (j : ℕ) :
    ContDiffAt ℝ ∞ (dz^[j] F) z := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [iterate_succ_apply']
    exact smooth_diff ih _

theorem iter_congr (h : F =ᶠ[𝓝 z] G) (j : ℕ) :
    dz^[j] F =ᶠ[𝓝 z] dz^[j] G := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [iterate_succ_apply',iterate_succ_apply']
    filter_upwards [eventually_eventually_nhds.mpr ih] with u hu
    exact diff_congr hu _

theorem iter_commute (h : ∀ᶠ u in 𝓝 z, ContDiffAt ℝ ∞ F u) (j : ℕ) :
    db (dz^[j] F) z = dz^[j] (db F) z := by
  induction j generalizing F with
  | zero => rfl
  | succ j ih =>
    rw [iterate_succ_apply,iterate_succ_apply dz (j) (db F),ih (h.mono fun _ hu => smooth_diff hu _)]
    apply EventuallyEq.eq_of_nhds
    apply iter_congr
    filter_upwards [h] with u hu
    exact commute hu _ _

theorem diff_sum {ι : Type} (s : Finset ι) (f : ι → ℂ → ℂ)
    (h : ∀ i ∈ s, DifferentiableAt ℝ (f i) z) (e : ℂ) :
    diff e (fun u => ∑ i ∈ s, f i u) z = ∑ i ∈ s, diff e (f i) z := by
  have he := HasFDerivAt.fun_sum (u := s) (fun i hi => (h i hi).hasFDerivAt)
  unfold diff
  rw [he.fderiv]
  simp only [_root_.sum_apply,Finset.mul_sum]
  rw [← Finset.sum_add_distrib,Finset.mul_sum]

theorem holo (h : DifferentiableAt ℂ F z) (e : ℂ) :
    diff e F z = (2:ℂ)⁻¹ * (1 + e * I) * deriv F z := by
  have hh := h.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  rw [diff,hh.fderiv]
  simp
  ring

theorem dz_holo (h : DifferentiableAt ℂ F z) : dz F z = deriv F z := by
  rw [dz,holo h]
  simp [I_mul_I]
  ring

theorem db_holo (h : DifferentiableAt ℂ F z) : db F z = 0 := by
  rw [db,holo h]
  simp

theorem dz_conj (h : DifferentiableAt ℂ F z) :
    dz (fun u => conj (F u)) z = 0 := by
  have hh := conjCLE.hasFDerivAt.comp z (h.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  unfold dz diff
  erw [hh.fderiv]
  simp
  ring_nf
  simp [I_sq]

end Jet

end MockCoefficients
