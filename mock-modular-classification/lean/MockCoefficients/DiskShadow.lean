module

public import MockCoefficients.ScaledTest

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Jet
open Complex Projection Filter Function MeasureTheory Metric
open scoped ComplexConjugate Topology ContDiff Classical


open UpperHalfPlane hiding I
open Arcs

variable {r : ℕ} {F G : ℂ → ℂ}

def localMap (z : ℍ) (u : ℂ) := (z:ℂ) + ((z.im/2:ℝ):ℂ)*u

theorem local_deriv (z : ℍ) (u : ℂ) :
    HasDerivAt (localMap z) ((z.im/2:ℝ):ℂ) u := by
  have hd := (((hasDerivAt_id' u).const_mul
    ((z.im/2:ℝ):ℂ)).const_add (z:ℂ))
  rw [mul_one] at hd
  exact hd

theorem local_height (z : ℍ) (u : ℂ) :
    (localMap z u).im = (z.im/2) * (2 + u.im) := by
  simp [localMap]
  ring

theorem local_upper (z : ℍ) {u : ℂ} (hu : u ∈ ball (0:ℂ) 2) :
    localMap z u ∈ upper := by
  simp only [mem_ball,dist_zero_right] at hu
  have hh := abs_lt.mp ((abs_im_le_norm u).trans_lt hu)
  change 0 < (localMap z u).im
  rw [local_height]
  exact mul_pos (half_pos z.im_pos) (by linarith)

theorem local_lower (z : ℍ) {u : ℂ} (hu : u ∈ closedBall (0:ℂ) 1) :
    z.im/2 ≤ (localMap z u).im := by
  simp only [mem_closedBall,dist_zero_right] at hu
  have hh := abs_le.mp ((abs_im_le_norm u).trans hu)
  rw [local_height]
  exact le_mul_of_one_le_right (half_pos z.im_pos).le (by linarith)

theorem local_smooth (h : WithShadow r F G) (z : ℍ)
    (u : ℂ) (hu : u ∈ closedBall (0:ℂ) 1) : ContDiffAt ℝ 1 (F ∘ localMap z) u := by
  have hu' : localMap z u ∈ upper := (half_pos z.im_pos).trans_le (local_lower z hu)
  exact ((h.smooth _ hu').of_le (by simp)).comp u
    (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id))

theorem local_db (h : WithShadow r F G) (z : ℍ) (u : ℂ) :
    db (F ∘ localMap z) u * probe r u =
      (I/2 * ((z.im/2:ℝ):ℂ)^(r+1)) * (conj (G (localMap z u)) * kernelWeight u) := by
  by_cases hu : u ∈ tsupport kernelWeight
  · have hh : localMap z u ∈ upper := (half_pos z.im_pos).trans_le
      (local_lower z (kernelWeight_test.2 hu))
    have he : ((localMap z u).im:ℂ) = ((z.im/2:ℝ):ℂ) * ordinate u := by
      rw [local_height]
      simp [ordinate]
    have hd := local_deriv z u
    rw [db_chain ((h.smooth _ hh).differentiableAt (by simp)) hd.differentiableAt,
      hd.deriv,conj_ofReal,db_shadow hh (h.shadow _ hh),delta_eq,he,mul_pow,mul_pow,
      ← probe_cancel r u,amp]
    have ht : (2:ℂ)*I ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
    field_simp
    ring
  · have hz : kernelWeight u = 0 := notMem_support.mp (fun hs => hu (subset_tsupport _ hs))
    simp [probe,hz]

theorem disk_shadow (h : WithShadow r F G) (z : ℍ) :
    (∫ u, (F ∘ localMap z) u * diff I (probe r) u) =
      - (I/2 * ((z.im/2:ℝ):ℂ)^(r+1) * (conj (G z) * ∫ u, kernelWeight u)) := by
  have hg : DifferentiableOn ℂ (G ∘ localMap z) (ball (0:ℂ) 2) := fun u hu =>
    ((h.holo _ (local_upper z hu)).comp u (local_deriv z u).differentiableAt).differentiableWithinAt
  have hi := (probe_test r).parts (local_smooth h z) I
  have he := disk_average hg
  simp only [comp_apply,show localMap z 0 = z by simp [localMap]] at he
  rw [hi]
  change - (∫ u, db (F ∘ localMap z) u * probe r u) = _
  simp_rw [local_db h z]
  rw [integral_const_mul,he]

end Jet
end MockCoefficients
