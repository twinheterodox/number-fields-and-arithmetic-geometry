module

public import MockCoefficients.ComparisonClass
public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.Eichler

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
open OAI.NumberTheory.Transcendence.MumfordTate.CForms
open scoped Matrix MatrixGroups
variable {Γ : Subgroup Change}

def polynomialRead (x : ℂ) (b : Eichler.Index r) : ℂ :=
  (-1 : ℂ)^r * Eichler.tensor (Eichler.slope x) b

theorem polynomialRead_weight (x z : ℂ) :
    ∑ b : Eichler.Index r, polynomialRead x b * Eichler.weight b z = (x-z)^r := by
  have e := Fintype.prod_sum (fun _ : Fin r => fun j => Eichler.slope x j * ![z, (1:ℂ)] j)
  simp only [Finset.prod_mul_distrib] at e
  simp only [polynomialRead,mul_assoc,← Finset.mul_sum,Eichler.tensor,Eichler.weight]
  rw [← e]
  simp only [Fin.sum_univ_two,Eichler.slope,Matrix.cons_val_zero,
    Matrix.cons_val_one,one_mul,mul_one,prod_const,card_univ,Fintype.card_fin,← mul_pow]
  congr 1
  ring

theorem coeff_mob (γ : Change) (x : ℂ) (hx : den γ x ≠ 0) (j : Fin 2) :
    den γ x * Eichler.coeff γ (mob γ x) j = Eichler.slope x j := by
  unfold den at hx
  fin_cases j <;> simp [Eichler.slope,Eichler.coeff,mob,den,frac] <;>
    field_simp <;> unfold lin
  · linear_combination det_one γ
  · linear_combination -x * det_one γ

theorem tensor_mob (γ : Change) (x : ℂ) (hx : den γ x ≠ 0) (b' : Eichler.Index r) :
    den γ x ^ r * (∑ b : Eichler.Index r, polynomialRead (mob γ x) b * Eichler.rep γ b b') =
      polynomialRead x b' := by
  simp only [polynomialRead,mul_assoc,← Finset.mul_sum,Eichler.coeff_tensor]
  rw [mul_left_comm]
  congr 1
  have he := congrArg (fun f : Fin 2 → ℂ => Eichler.tensor f b')
    (funext (coeff_mob γ x hx))
  simpa only [Eichler.tensor,Finset.prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] using he

end Jet
end MockCoefficients
