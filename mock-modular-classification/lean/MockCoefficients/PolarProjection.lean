module

public import MockCoefficients.PolarSpace

@[expose] public section
noncomputable section
namespace MockCoefficients
open Function


namespace Coordinates
open Complex Arcs
open UpperHalfPlane hiding I
open scoped Matrix MatrixGroups Modular ModularForm Classical

open Projection

theorem projection_scalar (q r j : ℕ) :
    IsAlgebraic ℚ ((q:ℂ)⁻¹ * (phase q r j)⁻¹) := by
  by_cases hq : q = 0
  · simp [hq,isAlgebraic_zero]
  have hr : IsAlgebraic ℚ (Projection.root q) :=
    .of_pow (Nat.pos_of_ne_zero hq) (by rw [(primitive (Nat.pos_of_ne_zero hq)).pow_eq_one]
                                        exact isAlgebraic_one)
  exact (isAlgebraic_natCast ..).inv.mul (hr.pow _).inv

/-- The actual finite Fourier projector preserves the polar condition at
every cusp. The input period w is a positive integer in the application. -/
theorem projected {K : IntermediateField ℚ ℂ} {k : ℤ} {H : ℂ → ℂ}
    (h : Polar K k (restrictH H)) (hK : algebraicClosure ℚ ℂ ≤ K)
    (w q r : ℕ) : Polar K k (restrictH (project w q r H)) := by
  have hh := h.sum_shift hK (fun j => w*(j:ℚ)/q) _ (projection_scalar q r) q
  suffices he : restrictH (project w q r H) = ∑ j ∈ Finset.range q,
      ((q:ℂ)⁻¹ * (phase q r j)⁻¹) • (restrictH H ∘ move one_pos ((w:ℚ)*j/q)) by
    rw [he]
    exact hh
  funext z
  simp [restrictH,project,average,Finset.mul_sum,Finset.sum_apply,
    move,affine,shift,mul_assoc]

end Coordinates

end MockCoefficients
