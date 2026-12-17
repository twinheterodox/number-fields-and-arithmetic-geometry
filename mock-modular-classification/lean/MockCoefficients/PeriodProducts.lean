module

public import MockCoefficients.FrameIndependent
public import MockCoefficients.MinorStabilize
public import MockCoefficients.MinorPrimitive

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

open Minors UpperHalfPlane Filter
variable {ι κ K : Type} [Fintype ι] [Fintype κ] [Field K]
variable {B : ℍ → Row} {H : ℂ → ℂ}

theorem products_independent {a b d : ι → ℕ} (hi : Injective fun i => (a i,b i,d i))
    {E : κ → ℍ → ℂ} (he : ∀ i g, g ∈ Γ → ∀ z : ℍ, E i (g • z) = E i z)
    {U : Set ℍ} (hl : LinearIndependent ℂ (fun i (z : U) => E i z))
    (h : ∀ z ∈ U, IndependentAt Γ B H z)
    {σ : K →+* ℂ} {t : ℍ → ℂ} {A : ι × κ → PowerSeries K}
    {L : ℍ → ℂ} (hL : ∀ z, L z ≠ 0)
    (ha : ∀ i, Expands σ t (A i) (fun z => L z * terms B H a b d E i z)) :
    LinearIndependent K A := by
  apply expansions_independent ha
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  apply Fintype.linearIndependent_iff.mp (terms_independent hi he hl h) c
  funext z
  apply mul_left_cancel₀ (hL z)
  have hz := congrFun hc z
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hz
  rw [Finset.sum_apply,Finset.mul_sum,Pi.zero_apply,mul_zero]
  simpa only [Pi.smul_apply,smul_eq_mul,mul_left_comm (L z)] using hz

theorem frame_products {a b d : ι → ℕ} (hi : Injective fun i => (a i,b i,d i))
    {E : κ → ℍ → ℂ} (he : ∀ i g, g ∈ Γ → ∀ z : ℍ, E i (g • z) = E i z)
    {U : Set ℍ} (hl : LinearIndependent ℂ (fun i (z : U) => E i z))
    (h : ∀ z ∈ U, IndependentAt Γ B H z)
    {σ : K →+* ℂ} {t : ℍ → ℂ} {A : ι × κ → PowerSeries K}
    {L : ℍ → ℂ} (hL : ∀ z, L z ≠ 0)
    (ha : ∀ i, Expands σ t (A i) (fun z => L z * terms B H a b d E i z)) :
    ∀ᶠ X : ℕ in atTop, LinearIndependent K (table X A).row :=
  cut_independent (products_independent hi he hl h hL ha)

end Monodromy
end MockCoefficients
