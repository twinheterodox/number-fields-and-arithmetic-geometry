module

public import MockCoefficients.ThetaExpansion
public import MockCoefficients.ThetaFrame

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

open UpperHalfPlane

def thetaDisc := cuspFunction 2 (clear 2 0 (restrictH jacobiTheta))

theorem theta_fourier : FourierAt 2 0 jacobiTheta (fun n => thetaCoeff n) := by
  refine ⟨by norm_num,fun z hz => ?_⟩
  have he := theta_expands (RingHom.id ℂ) ⟨z,hz⟩
  simp only [thetaSeries,PowerSeries.coeff_mk,RingHom.id_apply,param,pow_zero,one_mul] at he ⊢
  exact he

theorem theta_disc_analytic : AnalyticAt ℂ thetaDisc 0 :=
  theta_fourier.expansion.analytic

theorem theta_disc_zero : thetaDisc 0 = 1 := by
  have h := theta_fourier.coeff 0
  simpa [thetaDisc,entry,qExpansion_coeff,thetaCoeff] using h

theorem theta_disc_deriv : HasDerivAt thetaDisc 2 0 := by
  have h := theta_fourier.coeff 1
  have he : deriv thetaDisc 0 = 2 := by
    have h₁ : ∃ j : ℕ, j^2 = 1 := ⟨1,by norm_num⟩
    simpa [thetaDisc,entry,qExpansion_coeff,thetaCoeff,h₁] using h
  rw [← he]
  exact theta_disc_analytic.differentiableAt.hasDerivAt

theorem theta_disc_eq (z : ℍ) : thetaDisc (param z) = jacobiTheta z := by
  unfold thetaDisc param
  rw [eq_cuspFunction z (by norm_num) theta_fourier.expansion.per]
  simp [clear,restrictH]

theorem param_next (z : ℍ) : Periodic.qParam 2 (z+1) = -param z := by
  unfold param Periodic.qParam
  rw [mul_add,add_div,Complex.exp_add,mul_one,Complex.ofReal_ofNat,
    show 2*Real.pi*Complex.I/2 = Real.pi*Complex.I by ring,Complex.exp_pi_mul_I,mul_neg_one]

theorem theta_disc_next (z : ℍ) : thetaDisc (-param z) = jacobiTheta (z+1) := by
  rw [← param_next]
  exact theta_disc_eq ⟨z+1,by simpa using z.im_pos⟩

end Monodromy
end MockCoefficients
