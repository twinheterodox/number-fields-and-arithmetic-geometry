module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import MockCoefficients.ThetaRegular
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Wronskian
open Finset Function
open scoped Classical

open Filter
open scoped Topology
variable {f g u : ℂ → ℂ} {z : ℂ}

def transformed (g u f : ℂ → ℂ) (z : ℂ) := g z * f (u z)

def factors (g u : ℂ → ℂ) : ℕ → ℕ → ℂ → ℂ
  | 0, _ => g
  | n+1, i => fun z =>
    (if i ≤ n then deriv (factors g u n i) z else 0) +
    (if i = 0 then 0 else factors g u n (i-1) z * deriv u z)

theorem diagonal (g u : ℂ → ℂ) (n : ℕ) (z : ℂ) :
    factors g u n n z = g z * deriv u z ^ n := by
  induction n with
  | zero => simp [factors]
  | succ n ih => simp [factors,ih,pow_succ,mul_assoc]

theorem factors_analytic (hg : AnalyticAt ℂ g z) (hu : AnalyticAt ℂ u z)
    (n i : ℕ) : AnalyticAt ℂ (factors g u n i) z := by
  induction n generalizing i with
  | zero => exact hg
  | succ n ih =>
    rw [factors]
    by_cases hi : i ≤ n <;> by_cases hz : i = 0 <;>
      simp only [hi,hz,ite_true,ite_false,zero_add,add_zero] <;>
      first | exact (ih _).deriv | exact (ih _).mul hu.deriv |
        exact (ih _).deriv.add ((ih _).mul hu.deriv)

theorem analytic_derivatives (hf : AnalyticAt ℂ f z) (n : ℕ) :
    AnalyticAt ℂ (iteratedDeriv n f) z := by
  induction n with
  | zero => simpa using hf
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv

theorem factor_shift (g u f : ℂ → ℂ) (z : ℂ) (n : ℕ) :
    (∑ i ∈ range (n+1+1), factors g u (n+1) i z * iteratedDeriv i f (u z)) =
      ∑ i ∈ range (n+1), (deriv (factors g u n i) z * iteratedDeriv i f (u z) +
        factors g u n i z * (iteratedDeriv (i+1) f (u z) * deriv u z)) := by
  simp only [factors,add_mul,sum_add_distrib]
  congr 1
  · rw [sum_range_succ]
    simp only [Nat.not_succ_le_self,ite_false,zero_mul,add_zero]
    apply sum_congr rfl
    intro i hi
    rw [ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hi))]
  · rw [sum_range_succ']
    simp only [Nat.succ_ne_zero,ite_false,ite_true,Nat.add_sub_cancel,zero_mul,add_zero]
    apply sum_congr rfl
    intro i _
    ring

theorem chain (hg : AnalyticAt ℂ g z) (hu : AnalyticAt ℂ u z)
    (hf : AnalyticAt ℂ f (u z)) (n : ℕ) :
    iteratedDeriv n (transformed g u f) z =
      ∑ i ∈ range (n+1), factors g u n i z * iteratedDeriv i f (u z) := by
  induction n generalizing z with
  | zero => simp [factors,transformed]
  | succ n ih =>
    have he : iteratedDeriv n (transformed g u f) =ᶠ[𝓝 z]
        fun x => ∑ i ∈ range (n+1), factors g u n i x * iteratedDeriv i f (u x) := by
      filter_upwards [hg.eventually_analyticAt,hu.eventually_analyticAt,
        hu.continuousAt.eventually hf.eventually_analyticAt] with x hx hy hz
      exact ih hx hy hz
    rw [iteratedDeriv_succ,he.deriv_eq,factor_shift]
    refine (HasDerivAt.fun_sum (u := range (n+1)) fun i _ => ?_).deriv
    rw [iteratedDeriv_succ]
    exact (factors_analytic hg hu n i).differentiableAt.hasDerivAt.mul
      ((analytic_derivatives hf i).differentiableAt.hasDerivAt.comp z hu.differentiableAt.hasDerivAt)

end Wronskian
end MockCoefficients
