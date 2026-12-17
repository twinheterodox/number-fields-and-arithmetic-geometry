module

public import MockCoefficients.ThetaLinear

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Wronskian
open Finset Function
open scoped Classical

open Arcs Jet Monodromy UpperHalfPlane CongruenceSubgroup
open scoped Matrix MatrixGroups Modular ModularForm Topology
variable {g : Change}

theorem square_transform (hg : g ∈ Gamma 4) (z : ℍ) :
    thetaSquare (g • z : ℍ) = den g z * thetaSquare z := by
  rw [← mob_eq,weight_one_value (theta_level _ hg)]

theorem num_transform (hg : g ∈ Gamma 4) (z : ℍ) :
    numFun (g • z : ℍ) = den g z ^ 2 * numFun z := by
  rw [numFun,numFun,square_transform hg,← mob_eq,weight_one_value (next_invariant _ hg)]
  ring

theorem den_transform (hg : g ∈ Gamma 4) (z : ℍ) :
    denFun (g • z : ℍ) = den g z ^ 2 * denFun z := by
  rw [denFun,denFun,square_transform hg,mul_pow]

theorem square_deriv (hg : g ∈ Gamma 4) (z : ℍ) :
    deriv thetaSquare (g • z : ℍ) =
      ((g 1 0 : ℂ) * thetaSquare z + den g z * deriv thetaSquare z) * den g z ^ 2 := by
  rw [← weight_one_deriv (theta_level _ hg) theta_square_holo z,
    mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ (den_ne _ _)),mul_one]

theorem second_deriv {f : ℂ → ℂ} (hd : ∀ z ∈ upper, DifferentiableAt ℂ f z)
    (hf : ∀ z : ℍ, f (g • z : ℍ) = den g z ^ 2 * f z) (z : ℍ) :
    deriv f (g • z : ℍ) =
      (2 * den g z * (g 1 0 : ℂ) * f z + den g z ^ 2 * deriv f z) * den g z ^ 2 := by
  have hz : mob g z ∈ upper := by rw [mob_eq]; exact (g • z : ℍ).im_pos
  have h : HasDerivAt (mob g) ((den g z ^ 2)⁻¹) z := frac_deriv (det_one g) (den_ne g z)
  have he : (f ∘ mob g) =ᶠ[𝓝 (z:ℂ)] fun x => den g x ^ 2 * f x := by
    filter_upwards [upper_open.mem_nhds (show (z:ℂ) ∈ upper from z.im_pos)] with x hx
    change f (mob g (⟨x,hx⟩ : ℍ)) = den g x ^ 2 * f x
    rw [mob_eq]
    exact hf ⟨x,hx⟩
  have hD : HasDerivAt (den g) (g 1 0 : ℂ) z := lin_deriv _ _ _
  have ht := (((hd _ hz).hasDerivAt.comp (z:ℂ) h).congr_of_eventuallyEq he.symm).unique
    ((hD.pow 2).mul (hd _ z.im_pos).hasDerivAt)
  rw [mob_eq] at ht
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,Pi.pow_apply] at ht
  rw [← ht,mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ (den_ne _ _)),mul_one]

end Wronskian
end MockCoefficients
