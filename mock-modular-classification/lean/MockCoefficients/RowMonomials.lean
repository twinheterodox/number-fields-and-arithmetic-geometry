module

public import MockCoefficients.RowIndependence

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
variable {ι : Type} [Fintype ι]

def coordSum (c : ι → ℂ) (a b d : ι → ℕ) (v : Row) :=
  ∑ i, C (c i * v.1 ^ a i * v.2 ^ b i) * X ^ d i

theorem coord_bounded (c : ι → ℂ) (a b d : ι → ℕ) :
    BoundedFamily (coordSum c a b d) := by
  refine ⟨univ.sup d,fun v => ?_⟩
  unfold coordSum
  refine (natDegree_sum_le _ _).trans ?_
  apply Finset.sup_le
  intro i hi
  exact ((natDegree_C_mul_le _ _).trans_eq (natDegree_X_pow (R := ℂ) (d i))).trans (Finset.le_sup hi)

theorem coord_regular (c : ι → ℂ) (a b d : ι → ℕ) (j : ℕ) :
    Regular fun v => (coordSum c a b d v).coeff j := by
  simp only [coordSum,finsetSum_coeff,coeff_C_mul_X_pow]
  apply regular_sum (g := fun i v => if j = d i then c i * v.1 ^ a i * v.2 ^ b i else 0)
  intro i _
  by_cases h : j = d i
  · simp only [ite_eq_left h]
    exact ((Regular.scalar _).mul (Regular.fst.pow _)).mul (Regular.snd.pow _)
  · simp only [ite_eq_right h]
    exact .scalar 0

theorem coeff_vanish {c : ι → ℂ} {a b d : ι → ℕ}
    (h : ∀ v, coordSum c a b d v = 0) (j l m : ℕ) :
    ∑ i, (if l = a i then if m = b i then if j = d i then c i else 0 else 0 else 0) = 0 := by
  let p (x : ℂ) := ∑ i, C ((if j = d i then c i else 0) * x ^ a i) * X ^ b i
  have hp (x : ℂ) : p x = 0 := by
    apply zero_on_sequence _ (Nat.cast_injective (R := ℂ))
    intro y
    have he := congrArg (fun f : ℂ[X] => f.coeff j) (h (x,y))
    simp only [coordSum,finsetSum_coeff,coeff_C_mul_X_pow,coeff_zero] at he
    simpa only [p,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,ite_mul,zero_mul] using he
  let q := ∑ i, C (if m = b i then if j = d i then c i else 0 else 0) * X ^ a i
  have hq : q = 0 := by
    apply zero_on_sequence _ (Nat.cast_injective (R := ℂ))
    intro x
    have he := congrArg (fun f : ℂ[X] => f.coeff m) (hp x)
    simpa only [p,q,finsetSum_coeff,coeff_C_mul_X_pow,coeff_zero,eval_finsetSum,eval_mul,
      eval_C,eval_pow,eval_X,ite_mul,zero_mul] using he
  simpa only [q,finsetSum_coeff,coeff_C_mul_X_pow,coeff_zero] using
    congrArg (fun f : ℂ[X] => f.coeff l) hq

end Monodromy
end MockCoefficients
