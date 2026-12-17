module

public import MockCoefficients.JetExact
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

@[expose] public section
noncomputable section
namespace MockCoefficients
open Finset Function


namespace Jet
open Complex Projection Filter
open scoped ComplexConjugate Topology ContDiff Classical

open Polynomial
variable {r : ℕ}

theorem iter_polynomial (p : ℂ[X]) (j : ℕ) :
    dz^[j] (fun z => p.eval z) = fun z => ((derivative^[j]) p).eval z := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iterate_succ_apply',ih,iterate_succ_apply' (⇑derivative)]
    funext z
    have h := (derivative^[j] p).hasDerivAt z
    rw [dz_holo h.differentiableAt,h.deriv]

theorem iter_taylor (p : ℂ[X]) (z : ℂ) (j : ℕ) :
    dz^[j] (fun x => p.eval x) z = j.factorial * (taylor z p).coeff j := by
  rw [iter_polynomial,taylor_coeff,← factorial_smul_hasseDeriv]
  simp [nsmul_eq_mul]

theorem polynomial_section {p : ℂ[X]} (hp : p.natDegree ≤ r) (z x : ℂ) :
    sectionAt (fun u => p.eval u) r x z = p.eval x := by
  have h : (taylor z p).natDegree < r+1 := by rw [natDegree_taylor]; omega
  conv_rhs => rw [← taylor_eval_sub z p x, eval_eq_sum_range' h]
  refine sum_congr rfl fun j _ => ?_
  rw [term,iter_taylor,mono]
  have hn : (j.factorial:ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  field_simp

theorem polynomial_next {p : ℂ[X]} (hp : p.natDegree ≤ r) (z : ℂ) :
    dz^[r+1] (fun u => p.eval u) z = 0 := by
  rw [iter_polynomial,iterate_derivative_eq_zero (show p.natDegree < r+1 by omega)]
  exact Polynomial.eval_zero

def approx (F : ℂ → ℂ) (r : ℕ) (z : ℂ) : ℂ[X] :=
  taylor (-z) (∑ j ∈ range (r+1), C (dz^[j] F z / j.factorial) * X^j)

theorem approx_eval (F : ℂ → ℂ) (r : ℕ) (z x : ℂ) :
    (approx F r z).eval x = sectionAt F r x z := by
  rw [approx,taylor_eval,eval_finsetSum]
  refine sum_congr rfl fun j _ => ?_
  simp only [eval_mul,eval_C,eval_pow,eval_X,term,mono,sub_eq_add_neg,div_eq_mul_inv,mul_assoc]

theorem approx_degree (F : ℂ → ℂ) (r : ℕ) (z : ℂ) :
    (approx F r z).natDegree ≤ r := by
  rw [approx,natDegree_taylor]
  apply natDegree_sum_le_of_forall_le
  intro i hi
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_X_pow]
  exact Nat.le_of_lt_succ (mem_range.mp hi)

theorem approx_matches (F : ℂ → ℂ) (z : ℂ) {j : ℕ} (hj : j ≤ r) :
    dz^[j] (fun u => (approx F r z).eval u) z = dz^[j] F z := by
  rw [iter_taylor,approx,taylor_taylor,add_neg_cancel,taylor_zero,finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [sum_eq_single_of_mem j (mem_range.mpr (Nat.lt_succ_of_le hj))]
  · have hn : (j.factorial:ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
    simp
    field_simp
  · intro i _ hi
    simp [Ne.symm hi]

end Jet

end MockCoefficients
