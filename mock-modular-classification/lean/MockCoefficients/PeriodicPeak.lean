module

public import Mathlib.Analysis.Complex.AbsMax
public import MockCoefficients.LocalPrimitive

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Jet
open Complex Projection Filter Function
open scoped ComplexConjugate Topology ContDiff Classical

open UpperHalfPlane hiding I
open Arcs Coordinates Finset
open scoped Modular ModularForm

variable {M r q w d : ℕ} {F G : ℂ → ℂ} {z : ℂ}

open Metric
open scoped Manifold
variable {t : ℝ}

/-- On a fixed horoball, a bounded periodic holomorphic function
attains a maximum on the open upper half-plane. -/
theorem periodic_max (ht : 0 < t) (hp : ∀ u ∈ upper, F (u+t) = F u)
    (hd : ∀ u ∈ upper, DifferentiableAt ℂ F u) (hb : IsBoundedAtImInfty (restrictH F)) :
    ∃ z : ℍ, ∀ w : ℍ, 1 / 2 ≤ w.im → ‖F w‖ ≤ ‖F z‖ := by
  let R := Real.exp (-2 * Real.pi * (1/4) / t)
  have hr : 0 < R := Real.exp_pos _
  have hr' : R < 1 := by
    unfold R
    rw [Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos]) ht
  let g := cuspFunction t (restrictH F)
  have hg : DifferentiableOn ℂ g (ball 0 1) :=
    differentiableOn_cuspFunction_ball ht (restrict_period hp) (restrict_holo hd) hb
  have hs : closure (ball (0:ℂ) R) ⊆ ball 0 1 :=
    (closure_ball_subset_closedBall.trans (closedBall_subset_ball hr'))
  have ht' : DiffContOnCl ℂ g (ball 0 R) :=
    ⟨hg.mono (ball_subset_ball hr'.le),hg.continuousOn.mono hs⟩
  obtain ⟨q,hq,hm⟩ := Complex.exists_mem_frontier_isMaxOn_norm isBounded_ball
    ⟨0,mem_ball_self hr⟩ ht'
  have hl := mem_ball_zero_iff.mp (hs (frontier_subset_closure hq))
  rw [frontier_ball _ hr.ne',mem_sphere_zero_iff_norm] at hq
  have hn : q ≠ 0 := norm_ne_zero_iff.mp (hq.symm ▸ hr.ne')
  let z : ℍ := ⟨_,Periodic.im_invQParam_pos_of_norm_lt_one ht hl hn⟩
  have hz : Periodic.qParam t z = q := Periodic.qParam_right_inv ht.ne' hn
  have he (u : ℍ) : g (Periodic.qParam t u) = F u :=
    eq_cuspFunction u ht.ne' (restrict_period hp)
  refine ⟨z,fun w hw => ?_⟩
  rw [← he w,← he z,hz]
  exact hm (subset_closure (mem_ball_zero_iff.mpr
    ((Periodic.norm_qParam_lt_iff ht (1/4) w).mpr (by change 1/4 < w.im; linarith))))

end Jet
end MockCoefficients
