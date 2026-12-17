module

public import MockCoefficients.ThetaDisc

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Monodromy
open Polynomial Finset Function
open scoped Classical

open Arcs Jet CongruenceSubgroup
open OAI.NumberTheory.Transcendence.MumfordTate.CForms
open scoped Matrix MatrixGroups Modular ModularForm

variable {M r : ℕ} {Γ : Subgroup Change} {A : Change → TensorIndex r → ℂ}

open UpperHalfPlane Filter
open scoped Topology

def localCoord (t : ℂ) :=
  ((thetaDisc t)^4 - (thetaDisc (-t))^4) / (16 * (thetaDisc t)^4)

theorem local_zero : localCoord 0 = 0 := by
  simp [localCoord,theta_disc_zero]

theorem coord_analytic : AnalyticAt ℂ localCoord 0 := by
  have h := theta_disc_analytic.pow 4
  have h' : AnalyticAt ℂ (fun t => thetaDisc (-t)) 0 :=
    (show AnalyticAt ℂ thetaDisc (-0) by simpa using theta_disc_analytic).comp analyticAt_id.neg
  exact (h.sub (h'.pow 4)).div (analyticAt_const.mul h) (by simp [theta_disc_zero])

theorem local_deriv : HasDerivAt localCoord 1 0 := by
  have hn : HasDerivAt (fun t => thetaDisc (-t)) (-2) 0 := by
    have h := (show HasDerivAt thetaDisc 2 (-0) by simpa using theta_disc_deriv).comp
      0 (hasDerivAt_id' (0:ℂ)).neg
    rw [mul_neg_one] at h
    exact h
  have h := theta_disc_deriv.pow 4
  have he := (h.sub (hn.pow 4)).div (h.const_mul 16) (by simp [theta_disc_zero])
  norm_num [theta_disc_zero] at he
  exact he

theorem coord_param (z : ℍ) : thetaCoord z = localCoord (param z) := by
  rw [localCoord,theta_disc_eq,theta_disc_next,thetaCoord,nextSquare,thetaSquare,thetaSquare]
  simp only [← pow_mul]

theorem local_nonzero : ∀ᶠ t in 𝓝 (0:ℂ), thetaDisc t ≠ 0 ∧ deriv localCoord t ≠ 0 := by
  have ht : thetaDisc 0 ≠ 0 := by rw [theta_disc_zero]; exact one_ne_zero
  have hu : deriv localCoord 0 ≠ 0 := by rw [local_deriv.deriv]; exact one_ne_zero
  exact (theta_disc_analytic.continuousAt.eventually_ne ht).and
    (coord_analytic.deriv.continuousAt.eventually_ne hu)

end Monodromy
end MockCoefficients
