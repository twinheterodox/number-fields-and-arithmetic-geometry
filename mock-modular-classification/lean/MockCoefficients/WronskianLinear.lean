module

public import MockCoefficients.WronskianNonzero

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Wronskian
open Finset Function
open scoped Classical

open Matrix Filter
open scoped Topology
variable {n : ℕ} {z : ℂ} {f : Fin n → ℂ → ℂ}

def combine (f : Fin n → ℂ → ℂ) (A : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) (w : ℂ) :=
  ∑ i, f i w * A i j

theorem combine_jets (hf : ∀ i, AnalyticAt ℂ (f i) z) (A : Matrix (Fin n) (Fin n) ℂ) :
    jets (combine f A) z = jets f z * A := by
  ext i j
  simp only [jets,of_apply,Matrix.mul_apply]
  unfold combine
  rw [iteratedDeriv_fun_sum (I := univ) (f := fun k w => f k w * A k j)
    (fun k _ => ((hf k).mul analyticAt_const).contDiffAt)]
  refine sum_congr rfl fun k _ => ?_
  exact iteratedDeriv_mul_const_field (n := i.val) (f k) (A k j)

theorem combine_det (hf : ∀ i, AnalyticAt ℂ (f i) z) (A : Matrix (Fin n) (Fin n) ℂ) :
    determinant (combine f A) z = determinant f z * A.det := by
  rw [determinant,combine_jets hf,det_mul]
  rfl

theorem transform_det (hf : ∀ i, AnalyticAt ℂ (f i) z) {g u : ℂ → ℂ}
    (hg : AnalyticAt ℂ g z) (hu : AnalyticAt ℂ u z)
    (ht : ∀ i, AnalyticAt ℂ (f i) (u z)) (A : Matrix (Fin n) (Fin n) ℂ)
    (he : ∀ i, transformed g u (f i) =ᶠ[𝓝 z] combine f A i) :
    (∏ i : Fin n, g z * deriv u z ^ i.val) * determinant f (u z) =
      determinant f z * A.det := by
  rw [← transform hg hu ht,local_det he,combine_det hf]

end Wronskian
end MockCoefficients
