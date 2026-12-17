module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Fintype.Perm

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Minors
open Finset Function Matrix Module
open scoped Classical

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]

theorem sign_unit (u : ℤˣ) : ‖((u:ℤ):ℂ)‖ = 1 := by
  rcases Int.units_eq_one_or u with rfl|rfl <;> simp

theorem det_bound {M : Matrix I I ℂ} {U : ℝ} (h : ∀ i j, ‖M i j‖ ≤ U) :
    ‖M.det‖ ≤ (Nat.factorial (Fintype.card I) : ℝ) * U ^ Fintype.card I := by
  rw [Matrix.det_apply']
  refine (norm_sum_le _ _).trans ?_
  have he (σ : Equiv.Perm I) :
      ‖((Equiv.Perm.sign σ : ℤ):ℂ) * ∏ i, M (σ i) i‖ ≤ U ^ Fintype.card I := by
    rw [norm_mul,sign_unit,one_mul,norm_prod]
    simpa using Finset.prod_le_prod₀ (s := univ) (f := fun i => ‖M (σ i) i‖)
      (g := fun _ => U) (fun _ _ => norm_nonneg _) (fun i _ => h (σ i) i)
  exact (Finset.sum_le_sum (fun σ _ => he σ)).trans_eq (by
    rw [sum_const,card_univ,Fintype.card_perm,nsmul_eq_mul])

theorem det_bound_embedding {M : Matrix I I K} {U : ℝ} (σ : K →+* ℂ)
    (h : ∀ i j, ‖σ (M i j)‖ ≤ U) :
    ‖σ M.det‖ ≤ (Nat.factorial (Fintype.card I) : ℝ) * U ^ Fintype.card I := by
  rw [σ.map_det]
  exact det_bound h

end Minors
end MockCoefficients
