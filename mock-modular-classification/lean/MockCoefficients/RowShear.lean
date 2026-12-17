module

public import MockCoefficients.RowCurves

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Monodromy
open Polynomial Finset Function
open scoped Classical

variable {Z : Type} {m : ℕ}

theorem attained_bound {p : Z → ℂ[X]} (h : ∀ x, (p x).natDegree ≤ m)
    (hn : ∃ x, p x ≠ 0) :
    ∃ n, (∀ x, (p x).natDegree ≤ n) ∧ ∃ x, (p x).coeff n ≠ 0 := by
  induction m with
  | zero =>
    obtain ⟨x,hx⟩ := hn
    refine ⟨0,h,x,?_⟩
    have he := Nat.eq_zero_of_le_zero (h x)
    simpa only [leadingCoeff,he] using (leadingCoeff_ne_zero.mpr hx)
  | succ m ih =>
    by_cases he : ∃ x, (p x).coeff (m+1) ≠ 0
    · exact ⟨m+1,h,he⟩
    apply ih
    intro x
    rcases (h x).eq_or_lt with e|e
    · have h0 : p x = 0 := by
        apply leadingCoeff_eq_zero.mp
        rw [leadingCoeff,e]
        exact not_ne_iff.mp (fun hc => he ⟨x,hc⟩)
      simp [h0]
    · exact Nat.le_of_lt_succ e

variable {S : Submodule ℂ (Row → ℂ)} {t : ℕ → ℂ}

def UpStable (S : Submodule ℂ (Row → ℂ)) (t : ℕ → ℂ) :=
  ∀ f ∈ S, ∀ k, (fun v : Row => f (v.1,v.2 + t k * v.1)) ∈ S

def DownStable (S : Submodule ℂ (Row → ℂ)) (t : ℕ → ℂ) :=
  ∀ f ∈ S, ∀ k, (fun v : Row => f (v.1 + t k * v.2,v.2)) ∈ S

theorem shear_bound {p : ℂ[X]} (hp : p.natDegree ≤ m) (x y : ℂ) :
    ((taylor y p).comp (C x * X)).natDegree ≤ m := by
  refine natDegree_comp_le.trans ?_
  rw [natDegree_taylor]
  have he : (C x * X).natDegree ≤ 1 := (natDegree_C_mul_le x X).trans_eq natDegree_X
  exact (Nat.mul_le_mul hp he).trans_eq (Nat.mul_one _)

theorem shear_eval (p : ℂ[X]) (x y a : ℂ) :
    ((taylor y p).comp (C x * X)).eval a = p.eval (y+a*x) := by
  rw [eval_comp,eval_mul,eval_C,eval_X,taylor_eval,mul_comm x a,add_comm]

theorem shear_coeff {p : ℂ[X]} (hp : p.natDegree ≤ m) (x y : ℂ) :
    ((taylor y p).comp (C x * X)).coeff m = p.coeff m * x ^ m := by
  rw [comp_C_mul_X_coeff,taylor_top hp]

end Monodromy
end MockCoefficients
