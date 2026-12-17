module

public import MockCoefficients.RowRadial

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Monodromy
open Polynomial Finset Function
open scoped Classical

variable {p : Row → ℂ[X]} {f : Row → ℂ}

theorem radial_ext {a b : ℂ[X]} (h : ∀ x, a.eval x = b.eval x) : a = b := by
  apply sub_eq_zero.mp
  apply zero_on_sequence _ (Nat.cast_injective (R := ℂ))
  intro i
  rw [eval_sub,h,sub_self]

theorem Radial.scale (hp : Radial f p) (v : Row) (t : ℂ) (r : ℕ) :
    (p (ray t v)).coeff r = (p v).coeff r * t ^ r := by
  have he : p (ray t v) = (p v).comp (C t * X) := by
    apply radial_ext
    intro x
    rw [eval_comp,eval_mul,eval_C,eval_X,hp _ _,hp _ _]
    simp only [ray,mul_left_comm,mul_comm]
  rw [he,comp_C_mul_X_coeff]

theorem Radial.subtract (hp : Radial f p) {u : Row → Row} {a : Row → ℂ} {r : ℕ}
    (hu : ∀ v t, u (ray t v) = ray t (u v)) (ha : ∀ v t, a (ray t v) = t ^ r * a v)
    (h : ∀ v, f v - f (u v) = a v) (v : Row) :
    (p v).coeff r - (p (u v)).coeff r = a v := by
  have he : p v - p (u v) = C (a v) * X ^ r := by
    apply radial_ext
    intro x
    rw [eval_sub,eval_mul,eval_C,eval_pow,eval_X,hp _ _,hp _ _,← hu,h,ha,mul_comm]
  rw [← coeff_sub,he,coeff_C_mul_X_pow,ite_eq_left rfl]

end Monodromy
end MockCoefficients
