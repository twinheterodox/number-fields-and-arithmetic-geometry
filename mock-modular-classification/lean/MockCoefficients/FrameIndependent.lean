module

public import MockCoefficients.FrameMonomials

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
variable {ι κ : Type} [Fintype ι] [Fintype κ] {B : ℍ → Row} {H : ℂ → ℂ}

def terms (B : ℍ → Row) (H : ℂ → ℂ) (a b d : ι → ℕ)
    (E : κ → ℍ → ℂ) (u : ι × κ) (z : ℍ) :=
  E u.2 z * (B z).1 ^ a u.1 * (B z).2 ^ b u.1 * H z ^ d u.1

theorem terms_independent {a b d : ι → ℕ} (hi : Injective fun i => (a i,b i,d i))
    {E : κ → ℍ → ℂ} (he : ∀ i g, g ∈ Γ → ∀ z : ℍ, E i (g • z) = E i z)
    {U : Set ℍ} (hl : LinearIndependent ℂ (fun i (z : U) => E i z))
    (h : ∀ z ∈ U, IndependentAt Γ B H z) : LinearIndependent ℂ (terms B H a b d E) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  rintro ⟨i,j⟩
  apply Fintype.linearIndependent_iff.mp hl (fun k => c (i,k)) _ j
  funext z
  let w (l : ι) := ∑ k, c (l,k) * E k z
  change (∑ k, c (i,k) • (fun u : U => E k u)) z = 0
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply,smul_eq_mul]
  apply (h z z.property).monomials (c := w) hi _ i
  intro g hg
  have hz := congrFun hc (g • (z:ℍ))
  rw [Fintype.sum_prod_type,Finset.sum_apply] at hz
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,terms,he _ g hg,Pi.zero_apply] at hz
  simpa only [w,sum_mul,mul_assoc] using hz

theorem independent_parameters {u : ℍ → ℂ} {U : Set ℍ} (hu : Set.Infinite (u '' U))
    (n : ℕ) : LinearIndependent ℂ (fun i : Fin n => fun z : U => u z ^ i.val) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  let p : ℂ[X] := ∑ j : Fin n, C (c j) * X ^ j.val
  have he : p = 0 := by
    apply eq_zero_of_infinite_isRoot
    apply hu.mono
    rintro _ ⟨z,hz,rfl⟩
    have h0 := congrFun hc ⟨z,hz⟩
    rw [Finset.sum_apply] at h0
    simpa only [p,Set.mem_ofPred_eq,IsRoot.def,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,
      Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using h0
  have h0 := congrArg (fun q : ℂ[X] => q.coeff i.val) he
  simpa [p,finsetSum_coeff,coeff_C_mul_X_pow,Fin.val_inj] using h0

end Monodromy
end MockCoefficients
