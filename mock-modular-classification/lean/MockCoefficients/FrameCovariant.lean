module

public import MockCoefficients.FrameGenerators

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace FrameSpan
open Finset Function
open scoped Classical

open Arcs Jet Wronskian Monodromy UpperHalfPlane CongruenceSubgroup Filter
open scoped Matrix MatrixGroups Modular ModularForm Topology
variable {Γ : Subgroup Change} {a b k : ℕ} {f : ℂ → ℂ}

def twist (w : ℕ) (g : Change) := slope w * (g 1 0 : ℂ)

theorem power_delta (k : ℕ) (x y : ℂ) :
    k*x^(k-1)*y*x^2 = k*y*x^(k+1) := by
  cases k with
  | zero => simp
  | succ k => rw [Nat.add_sub_cancel,pow_succ,pow_succ]; ring

theorem Scalar.delta_transform (h : Scalar Γ k a f) (w : ℕ)
    {g : Change} (hg : g ∈ Γ) (z : ℍ) :
    delta w f (g • z : ℍ) =
      den g z ^ (k+2) * delta w f z + k * twist w g * den g z ^ (k+1) * f z := by
  have hz : mob g z ∈ upper := by rw [mob_eq]; exact (g • z : ℍ).im_pos
  have hm : HasDerivAt (mob g) ((den g z ^ 2)⁻¹) z := frac_deriv (det_one g) (den_ne g z)
  have he : (f ∘ mob g) =ᶠ[𝓝 (z:ℂ)] fun x => den g x ^ k * f x := by
    filter_upwards [upper_open.mem_nhds (show (z:ℂ) ∈ upper from z.im_pos)] with x hx
    change f (mob g (⟨x,hx⟩ : ℍ)) = den g x ^ k * f x
    rw [mob_eq]
    exact h.transform g hg ⟨x,hx⟩
  have hD : HasDerivAt (den g) (g 1 0 : ℂ) z := lin_deriv _ _ _
  have ht := ((((h.holo _ hz).differentiableAt.hasDerivAt.comp (z:ℂ) hm).congr_of_eventuallyEq
    he.symm).unique ((hD.pow k).mul (h.holo _ z.im_pos).differentiableAt.hasDerivAt))
  rw [mob_eq] at ht
  simp only [Pi.pow_apply] at ht
  have hx := congrArg (· * den g z ^ 2) ht
  rw [mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ (den_ne g z)),mul_one] at hx
  rw [delta,delta,hx,twist,pow_add (den g z) k 2]
  linear_combination slope w * f z * power_delta k (den g z) (g 1 0)

def covariant (w k : ℕ) (f : ℂ → ℂ) (z : ℂ) :=
  thetaSquare z * delta w f z - k * delta w thetaSquare z * f z

theorem Scalar.covariant (h : Scalar Γ k a f) (hΓ : Γ ≤ Gamma 4) (w : ℕ) :
    Scalar Γ (k+3) a (FrameSpan.covariant w k f) := by
  have ht := base_scalar hΓ
  refine ⟨?_,fun g hg z => ?_⟩
  · have h₁ := ht.toGrowth.mul (h.toGrowth.delta w)
    have h₂ := ((ht.toGrowth.delta w).scale k).mul h.toGrowth
    rw [zero_add] at h₁ h₂
    exact h₁.sub h₂
  rw [FrameSpan.covariant,FrameSpan.covariant,h.transform g hg,ht.transform g hg,
    h.delta_transform w hg,ht.delta_transform w hg,pow_add (den g z) k 3,
    pow_add (den g z) k 2,pow_succ (den g z) k]
  push_cast
  ring

end FrameSpan
end MockCoefficients
