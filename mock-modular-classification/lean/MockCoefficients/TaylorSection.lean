module

public import MockCoefficients.ShadowDerivatives

@[expose] public section
noncomputable section
namespace MockCoefficients
open Finset Function


namespace Jet
open Complex Projection Filter
open scoped ComplexConjugate Topology ContDiff Classical

def mono (j : ℕ) (X z : ℂ) := (j.factorial:ℂ)⁻¹ * (X-z)^j
def term (F : ℂ → ℂ) (j : ℕ) (X z : ℂ) := dz^[j] F z * mono j X z
def sectionAt (F : ℂ → ℂ) (r : ℕ) (X z : ℂ) :=
  ∑ j ∈ range (r+1), term F j X z

variable {F G : ℂ → ℂ} {z : ℂ} {r : ℕ}

theorem mono_holo (j : ℕ) (X z : ℂ) : DifferentiableAt ℂ (mono j X) z := by
  unfold mono
  fun_prop

theorem mono_zero (X z : ℂ) : mono 0 X z = 1 := by simp [mono]

theorem dz_mono_zero (X z : ℂ) : dz (mono 0 X) z = 0 := by
  rw [dz_holo (mono_holo _ _ _),show mono 0 X = fun _ => 1 from funext (mono_zero X)]
  simp

theorem dz_mono (j : ℕ) (X z : ℂ) : dz (mono (j+1) X) z = -mono j X z := by
  have hh := (((hasDerivAt_id' z).const_sub X).pow (j+1)).const_mul
    (((j+1).factorial:ℂ)⁻¹)
  rw [dz_holo (mono_holo _ _ _)]
  unfold mono
  erw [hh.deriv]
  have hn : (j:ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,Nat.add_sub_cancel]
  field_simp

theorem diff_term (h : ContDiffAt ℝ ∞ F z) (e X : ℂ) (j : ℕ) :
    diff e (term F j X) z = diff e (dz^[j] F) z * mono j X z +
      dz^[j] F z * diff e (mono j X) z :=
  diff_mul ((iter_smooth h _).differentiableAt (by simp))
    ((mono_holo j X z).restrictScalars ℝ) _

theorem term_smooth (h : ContDiffAt ℝ ∞ F z) (X : ℂ) (j : ℕ) :
    DifferentiableAt ℝ (term F j X) z :=
  ((iter_smooth h _).differentiableAt (by simp)).mul ((mono_holo j X z).restrictScalars ℝ)

theorem section_diff (h : ContDiffAt ℝ ∞ F z) (r : ℕ) (e X : ℂ) :
    diff e (sectionAt F r X) z = ∑ j ∈ range (r+1),
      (diff e (dz^[j] F) z * mono j X z + dz^[j] F z * diff e (mono j X) z) := by
  unfold sectionAt
  rw [diff_sum _ (fun j => term F j X) (fun j _ => term_smooth h X j)]
  exact sum_congr rfl (fun j _ => diff_term h e X j)

theorem dz_section (h : ContDiffAt ℝ ∞ F z) (r : ℕ) (X : ℂ) :
    dz (sectionAt F r X) z = dz^[r+1] F z * mono r X z := by
  change diff (-I) _ z = _
  rw [section_diff h]
  induction r with
  | zero =>
    rw [show 0+1 = 1 from rfl,Finset.sum_range_one,show diff (-I) (mono 0 X) z = 0 from dz_mono_zero X z,
      mul_zero,add_zero]
    rfl
  | succ r ih =>
    rw [sum_range_succ,ih,show diff (-I) (mono (r+1) X) z = -mono r X z from dz_mono r X z,
      iterate_succ_apply' dz (r+1)]
    unfold dz
    ring

end Jet

end MockCoefficients
