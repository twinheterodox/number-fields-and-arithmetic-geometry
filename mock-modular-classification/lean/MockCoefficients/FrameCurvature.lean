module

public import MockCoefficients.FrameCovariant

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace FrameSpan
open Finset Function
open scoped Classical

open Arcs Jet Wronskian Monodromy UpperHalfPlane CongruenceSubgroup Filter
open scoped Matrix MatrixGroups Modular ModularForm Topology
variable {Γ : Subgroup Change}

def line (w : ℕ) := delta w thetaSquare

theorem line_transform (w : ℕ) {g : Change} (hg : g ∈ Gamma 4) (z : ℍ) :
    line w (g • z : ℍ) = den g z ^ 3 * line w z + twist w g * den g z ^ 2 * thetaSquare z := by
  simpa only [line,Nat.cast_one,one_mul] using (base_scalar le_rfl).delta_transform w hg z

theorem line_growth (w : ℕ) : Growth 0 (line w) :=
  (base_scalar le_rfl).toGrowth.delta w

theorem line_delta (w : ℕ) {g : Change} (hg : g ∈ Gamma 4) (z : ℍ) :
    delta w (line w) (g • z : ℍ) =
      den g z ^ 5 * delta w (line w) z + 4 * twist w g * den g z ^ 4 * line w z +
        2 * twist w g ^ 2 * den g z ^ 3 * thetaSquare z := by
  have hz : mob g z ∈ upper := by rw [mob_eq]; exact (g • z : ℍ).im_pos
  have hm : HasDerivAt (mob g) ((den g z ^ 2)⁻¹) z := frac_deriv (det_one g) (den_ne g z)
  have he : (line w ∘ mob g) =ᶠ[𝓝 (z:ℂ)] fun x =>
      den g x ^ 3 * line w x + twist w g * den g x ^ 2 * thetaSquare x := by
    filter_upwards [upper_open.mem_nhds (show (z:ℂ) ∈ upper from z.im_pos)] with x hx
    change line w (mob g (⟨x,hx⟩ : ℍ)) = _
    rw [mob_eq]
    exact line_transform w hg ⟨x,hx⟩
  have hD : HasDerivAt (den g) (g 1 0 : ℂ) z := lin_deriv _ _ _
  have h := (line_growth w).holo
  have ht := (((h _ hz).differentiableAt.hasDerivAt.comp (z:ℂ) hm).congr_of_eventuallyEq
    he.symm).unique (((hD.pow 3).mul (h _ z.im_pos).differentiableAt.hasDerivAt).add
      (((hD.pow 2).const_mul (twist w g)).mul (theta_square_holo _ z.im_pos).hasDerivAt))
  rw [mob_eq] at ht
  simp only [Pi.pow_apply,Nat.reduceSub,Nat.cast_ofNat,pow_one] at ht
  have hx := congrArg (· * den g z ^ 2) ht
  rw [mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ (den_ne g z)),mul_one] at hx
  rw [delta,delta,hx]
  unfold twist line delta
  ring

def curvature (w : ℕ) (z : ℂ) := thetaSquare z * delta w (line w) z - 2 * line w z ^ 2

theorem scalar_curvature (hΓ : Γ ≤ Gamma 4) (w : ℕ) :
    Scalar Γ 6 0 (curvature w) := by
  refine ⟨((base_scalar hΓ).toGrowth.mul ((line_growth w).delta w)).sub
    (((line_growth w).pow 2).scale 2),fun g hg z => ?_⟩
  rw [curvature,curvature,square_transform (hΓ hg),line_delta w (hΓ hg),
    line_transform w (hΓ hg)]
  ring

end FrameSpan
end MockCoefficients
