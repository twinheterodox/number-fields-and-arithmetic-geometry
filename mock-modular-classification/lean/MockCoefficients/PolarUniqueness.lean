module

public import MockCoefficients.PolarProjection

@[expose] public section
noncomputable section
namespace MockCoefficients
open Function


namespace Coordinates
open Complex Arcs
open UpperHalfPlane hiding I
open scoped Matrix MatrixGroups Modular ModularForm Classical

open Filter
open scoped Topology

def principalSum (s : Finset ℚ) (c : ℚ → ℂ) (z : ℍ) :=
  ∑ t ∈ s, c t * exponential t z

theorem tendsto_exponential {r : ℚ} (h : r < 0) :
    Tendsto (exponential r) atImInfty (𝓝 0) := by
  have hr : 0 < -(r:ℝ) := by exact neg_pos.mpr (by exact_mod_cast h)
  have he : exponential r = fun z : ℍ => Periodic.qParam (-(r:ℝ))⁻¹ z := by
    funext z
    rw [exponential,Periodic.qParam]
    congr 1
    push_cast
    rw [div_inv_eq_mul]
    ring
  rw [he]
  exact qParam_tendsto_atImInfty (inv_pos.mpr hr)

theorem exponential_mul (t r : ℚ) (z : ℍ) :
    exponential (-r) z * exponential t z = exponential (t-r) z := by
  unfold exponential
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Multiplication by the fastest decaying reciprocal extracts the top
nonzero coefficient, so a bounded polar polynomial must vanish. -/
theorem principalSum_zero {s : Finset ℚ} {c : ℚ → ℂ} (hs : ∀ t ∈ s, 0 < t)
    (hb : IsBoundedAtImInfty (principalSum s c)) (t : ℚ) (ht : t ∈ s) : c t = 0 := by
  by_contra h
  obtain ⟨r,hr,hm⟩ := Finset.exists_max_image (s.filter (fun u => c u ≠ 0)) id
    ⟨t,Finset.mem_filter.mpr ⟨ht,h⟩⟩
  obtain ⟨hr,hn⟩ := Finset.mem_filter.mp hr
  have hz := (tendsto_exponential (neg_neg_of_pos (hs r hr))).zero_mul_isBoundedUnder_le
    hb.isBoundedUnder_le
  have ht' : Tendsto (fun z => exponential (-r) z * principalSum s c z) atImInfty
      (𝓝 (∑ u ∈ s, if u = r then c u else 0)) := by
    simp only [principalSum,Finset.mul_sum]
    apply tendsto_finsetSum
    intro u hu
    simp only [mul_left_comm (exponential (-r) _) (c u),exponential_mul]
    by_cases he : u = r
    · subst u
      simp [exponential]
    rw [ite_eq_right he]
    by_cases hc : c u = 0
    · simp [hc]
    have hu' : u ≤ r := hm u (Finset.mem_filter.mpr ⟨hu,hc⟩)
    simpa using (tendsto_exponential (sub_neg.mpr (lt_of_le_of_ne hu' he))).const_mul (c u)
  rw [Finset.sum_ite_eq',ite_eq_left hr] at ht'
  exact hn (tendsto_nhds_unique ht' hz)

end Coordinates

end MockCoefficients
