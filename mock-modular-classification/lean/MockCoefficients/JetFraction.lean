module

public import MockCoefficients.JetRemainder

@[expose] public section
noncomputable section
namespace MockCoefficients
open Finset Function


namespace Jet
open Complex Projection Filter
open scoped ComplexConjugate Topology ContDiff Classical

open Polynomial

def lin (a b z : ℂ) := a*z+b
def frac (a b c d z : ℂ) := lin a b z / lin c d z
def weight (c d : ℂ) (r : ℕ) (z : ℂ) := lin c d z ^ r

def linearPoly (a b : ℂ) : ℂ[X] := C a * X + C b

theorem linear_degree (a b : ℂ) : (linearPoly a b).natDegree ≤ 1 := by
  refine natDegree_add_le_of_degree_le ?_ (by simp)
  exact (natDegree_C_mul_le _ _).trans (by simp)

def liftPoly (a b c d : ℂ) (r : ℕ) (p : ℂ[X]) : ℂ[X] :=
  ∑ j ∈ range (r+1), C (p.coeff j) * (linearPoly a b ^ j * linearPoly c d ^ (r-j))

theorem lift_degree (a b c d : ℂ) (r : ℕ) (p : ℂ[X]) :
    (liftPoly a b c d r p).natDegree ≤ r := by
  apply natDegree_sum_le_of_forall_le
  intro j hj
  refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
  have h₁ := natDegree_pow_le_of_le j (linear_degree a b)
  have h₂ := natDegree_pow_le_of_le (r-j) (linear_degree c d)
  have hj' := mem_range.mp hj
  omega

variable {a b c d z : ℂ} {r : ℕ}

theorem lift_eval {p : ℂ[X]} (hp : p.natDegree ≤ r) (hz : lin c d z ≠ 0) :
    (liftPoly a b c d r p).eval z =
      weight c d r z * p.eval (frac a b c d z) := by
  rw [liftPoly,eval_finsetSum,eval_eq_sum_range' (Nat.lt_succ_of_le hp),Finset.mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  simp only [eval_mul,eval_C,eval_pow,linearPoly,eval_add,eval_X]
  change p.coeff j * (lin a b z ^ j * lin c d z ^ (r-j)) =
    lin c d z ^ r * (p.coeff j * (lin a b z / lin c d z) ^ j)
  rw [pow_sub₀ _ hz hj',div_pow]
  ring

theorem lin_deriv (a b z : ℂ) : HasDerivAt (lin a b) a z := by
  have h := ((hasDerivAt_id' z).const_mul a).add_const b
  rw [mul_one] at h
  exact h

theorem frac_deriv (h : a*d-b*c = 1) (hz : lin c d z ≠ 0) :
    HasDerivAt (frac a b c d) ((lin c d z ^ 2)⁻¹) z := by
  have he := (lin_deriv a b z).div (lin_deriv c d z) hz
  rw [show a * lin c d z - lin a b z * c = 1 by unfold lin; linear_combination h,one_div] at he
  exact he

theorem lin_smooth (a b z : ℂ) : ContDiffAt ℝ ∞ (lin a b) z := by
  unfold lin
  fun_prop

end Jet

end MockCoefficients
