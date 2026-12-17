module

public import MockCoefficients.ThetaUniformizer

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

def regularPoints : Set ℍ :=
  {z | thetaSquare z ≠ 0 ∧ deriv thetaCoord z ≠ 0}

theorem param_tendsto : Tendsto param atImInfty (𝓝[≠] (0:ℂ)) :=
  (Periodic.qParam_tendsto (show (0:ℝ) < 2 by norm_num)).comp tendsto_coe_atImInfty

theorem regular_near : ∀ᶠ z in atImInfty, z ∈ regularPoints := by
  have hl := coord_analytic.eventually_analyticAt
  filter_upwards [(param_tendsto.mono_right nhdsWithin_le_nhds).eventually (local_nonzero.and hl)]
    with z hz
  obtain ⟨⟨hb,hu⟩,ha⟩ := hz
  refine ⟨pow_ne_zero _ (by rwa [theta_disc_eq] at hb),?_⟩
  have he : localCoord ∘ Periodic.qParam 2 =ᶠ[𝓝 (z:ℂ)] thetaCoord := by
    filter_upwards [upper_open.mem_nhds (show (z:ℂ) ∈ upper from z.im_pos)] with x hx
    exact (coord_param ⟨x,hx⟩).symm
  have hp := mode_deriv 2 1 z
  simp only [pow_one] at hp
  have hd := (ha.differentiableAt.hasDerivAt.comp (z:ℂ) hp).congr_of_eventuallyEq he.symm
  rw [hd.deriv]
  refine mul_ne_zero hu (mul_ne_zero ?_ (Periodic.qParam_ne_zero _))
  simp [Jet.frequency,Jet.scale_ne]

theorem coord_infinite :
    Set.Infinite ((fun z : ℍ => thetaCoord z) '' regularPoints) := by
  intro hfin
  have he (c : ℂ) : ∀ᶠ z : ℍ in atImInfty, thetaCoord (z:ℂ) ≠ c := by
    filter_upwards [param_tendsto.eventually (local_deriv.eventually_ne
      (c := c) one_ne_zero)] with z hz
    rwa [coord_param]
  have h : ∀ᶠ z : ℍ in atImInfty, ∀ c ∈ (fun u : ℍ => thetaCoord u) '' regularPoints,
      thetaCoord z ≠ c := (eventually_all_finite hfin).mpr (fun c _ => he c)
  obtain ⟨z,hz,hc⟩ := (regular_near.and h).exists
  exact hc _ ⟨z,hz,rfl⟩ rfl

end Monodromy
end MockCoefficients
