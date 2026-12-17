module

public import MockCoefficients.WronskianChain
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Wronskian
open Finset Function
open scoped Classical

open Matrix
variable {n : ℕ} {f : Fin n → ℂ → ℂ} {g u : ℂ → ℂ} {z : ℂ}

def jets (f : Fin n → ℂ → ℂ) (z : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  .of fun i j => iteratedDeriv i.val (f j) z

def determinant (f : Fin n → ℂ → ℂ) (z : ℂ) := (jets f z).det

def triangular (g u : ℂ → ℂ) (z : ℂ) (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  .of fun i j => if j ≤ i then factors g u i.val j.val z else 0

theorem triangular_det (g u : ℂ → ℂ) (z : ℂ) (n : ℕ) :
    (triangular g u z n).det = ∏ i : Fin n, g z * deriv u z ^ i.val := by
  have h : (triangular g u z n).IsLowerTriangular := by
    intro i j hij
    exact ite_eq_right (not_le.mpr (show i < j from hij))
  rw [det_of_isLowerTriangular _ h]
  exact prod_congr rfl fun i _ => by simp [triangular,diagonal]

theorem sum_prefix (i : Fin n) (a : ℕ → ℂ) :
    (∑ k : Fin n, if k ≤ i then a k.val else 0) = ∑ k ∈ range (i.val+1), a k := by
  change (∑ k : Fin n, if k.val ≤ i.val then a k.val else 0) = _
  rw [Fin.sum_univ_eq_sum_range (fun k => if k ≤ i.val then a k else 0) n,
    ← sum_filter]
  congr 1
  ext k
  simp only [mem_filter,mem_range]
  omega

theorem transform_matrix (hg : AnalyticAt ℂ g z) (hu : AnalyticAt ℂ u z)
    (hf : ∀ i, AnalyticAt ℂ (f i) (u z)) :
    jets (fun i => transformed g u (f i)) z = triangular g u z n * jets f (u z) := by
  ext i j
  simp only [Matrix.mul_apply,jets,triangular,of_apply,ite_mul,zero_mul]
  rw [chain hg hu (hf j),sum_prefix i (fun k => factors g u i.val k z * iteratedDeriv k (f j) (u z))]

theorem transform (hg : AnalyticAt ℂ g z) (hu : AnalyticAt ℂ u z)
    (hf : ∀ i, AnalyticAt ℂ (f i) (u z)) :
    determinant (fun i => transformed g u (f i)) z =
      (∏ i : Fin n, g z * deriv u z ^ i.val) * determinant f (u z) := by
  rw [determinant,transform_matrix hg hu hf,det_mul,triangular_det]
  rfl

end Wronskian
end MockCoefficients
