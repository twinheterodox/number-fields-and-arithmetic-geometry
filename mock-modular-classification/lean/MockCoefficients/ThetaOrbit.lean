module

public import MockCoefficients.ThetaProducts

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

theorem regular_stable {g : Change} (hg : g ∈ Gamma 4)
    {z : ℍ} (hz : z ∈ regularPoints) : g • z ∈ regularPoints := by
  have h := weight_one_value (theta_level _ hg) z
  rw [mob_eq] at h
  refine ⟨?_,fun he => hz.2 (by rw [← coord_deriv hg hz.1,he,zero_mul])⟩
  rw [h]
  exact mul_ne_zero (den_ne g z) hz.1

theorem orbit_independent {ι : Type} [Fintype ι] {a b d : ι → ℕ}
    (hi : Injective fun i => (a i,b i,d i)) {H : ℂ → ℂ} {m : ℕ}
    (hΓ : Γ ≤ Gamma 4)
    (h : ∀ z ∈ regularPoints, IndependentAt Γ (periods thetaSquare thetaCoord) H z)
    {A : ι × Fin m → ℍ → ℂ} {L : ℍ → ℂ} (hL : ∀ z ∈ regularPoints, L z ≠ 0)
    (ha : ∀ i, ∀ z ∈ regularPoints, A i z =
      L z * terms (periods thetaSquare thetaCoord) H a b d (parameterPowers m) i z) :
    LinearIndependent ℂ A := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  rintro ⟨i,j⟩
  apply Fintype.linearIndependent_iff.mp (independent_parameters coord_infinite m)
    (fun k => c (i,k)) _ j
  funext z
  let w (l : ι) := ∑ k, c (l,k) * parameterPowers m k z
  rw [Finset.sum_apply]
  apply (h z z.property).monomials (c := w) hi _ i
  intro g hg
  have hz := congrFun hc (g • (z:ℍ))
  have hu := regular_stable (hΓ hg) z.property
  rw [Fintype.sum_prod_type,Finset.sum_apply] at hz
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,ha _ _ hu,terms,
    parameters_fixed _ _ _ (hΓ hg),Pi.zero_apply] at hz
  apply mul_left_cancel₀ (hL _ hu)
  rw [mul_zero]
  simp_rw [mul_left_comm _ (L _) _] at hz
  simpa only [w,sum_mul,mul_sum,mul_assoc] using hz

end Monodromy
end MockCoefficients
