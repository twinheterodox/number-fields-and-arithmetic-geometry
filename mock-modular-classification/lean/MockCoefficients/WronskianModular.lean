module

public import MockCoefficients.WronskianLinear
public import MockCoefficients.ModularBol

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Wronskian
open Finset Function
open scoped Classical

open Arcs Jet Filter UpperHalfPlane
open scoped Topology Matrix MatrixGroups Modular ModularForm
variable {n : ℕ} {f : Fin n → ℂ → ℂ}

def degree (n k : ℕ) := ∑ i : Fin n, (k + 2*i.val)

theorem degree_bound (n k : ℕ) : degree n k ≤ n*(k+2*n) := by
  calc
    degree n k ≤ ∑ _ : Fin n, (k + 2*n) :=
      sum_le_sum fun i _ => Nat.add_le_add_left (Nat.mul_le_mul_left 2 i.isLt.le) _
    _ = _ := by simp [smul_eq_mul]

theorem analytic_linear (a b z : ℂ) : AnalyticAt ℂ (lin a b) z :=
  (analyticAt_const.mul analyticAt_id).add analyticAt_const

theorem analytic_mob (g : Change) (z : ℍ) : AnalyticAt ℂ (mob g) (z:ℂ) :=
  (analytic_linear _ _ _).div (analytic_linear _ _ _) (den_ne g z)

def actionFactor (g : Change) (k : ℕ) (z : ℂ) := (den g z ^ k)⁻¹

theorem analytic_action (g : Change) (k : ℕ) (z : ℍ) :
    AnalyticAt ℂ (actionFactor g k) (z:ℂ) :=
  ((analytic_linear _ _ _).pow k).inv (pow_ne_zero _ (den_ne g z))

theorem modular_product (g : Change) (k n : ℕ) (z : ℍ) :
    (∏ i : Fin n, actionFactor g k z * deriv (mob g) z ^ i.val) =
      actionFactor g (degree n k) z := by
  have hd : HasDerivAt (mob g) ((den g z ^ 2)⁻¹) z := frac_deriv (det_one g) (den_ne g z)
  simp only [hd.deriv,actionFactor,degree,inv_pow,← pow_mul,← mul_inv,← pow_add]
  rw [prod_inv_distrib,prod_pow_eq_pow_sum]

theorem modular_det (hf : ∀ i, AnalyticOnNhd ℂ (f i) upper)
    (g : Change) (k : ℕ) (A : Matrix (Fin n) (Fin n) ℂ)
    (he : ∀ i, ∀ z ∈ upper, actionFactor g k z * f i (mob g z) = combine f A i z)
    (z : ℍ) : actionFactor g (degree n k) z * determinant f (mob g z) =
        determinant f z * A.det := by
  rw [← modular_product]
  apply transform_det (fun i => hf i z z.im_pos) (analytic_action g k z) (analytic_mob g z) _ A
  · exact fun i => Filter.eventually_of_mem (upper_open.mem_nhds z.im_pos) (fun _ hz => he i _ hz)
  · intro i
    rw [mob_eq]
    exact hf i _ (g • z).im_pos

end Wronskian
end MockCoefficients
