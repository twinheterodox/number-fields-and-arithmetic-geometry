module

public import MockCoefficients.FrameLevel
public import MockCoefficients.FrameSlow
public import MockCoefficients.FrameModular

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace FrameSpan
open Finset Function
open scoped Classical

open Arcs Jet Wronskian Monodromy UpperHalfPlane CongruenceSubgroup
open scoped Matrix MatrixGroups Modular ModularForm
variable {w q : ℕ} {Γ : Subgroup Change}

theorem growth_slow {f : ℂ → ℂ} (hd : ∀ z ∈ upper, DifferentiableAt ℂ f z)
    (h : ∀ g : Change, Slow (fun z => f (g • z : ℍ))) : Growth 0 f :=
  ⟨holo_analytic hd,fun p x hx => h p _ (by simpa using hx)⟩

theorem base_scalar (hΓ : Γ ≤ Gamma 4) : Scalar Γ 1 0 thetaSquare :=
  scalar_of (growth_slow theta_square_holo slow_square) (fun _ hg => theta_level _ (hΓ hg))

theorem ratio_scalar (hΓ : Γ ≤ Gamma 4) : Scalar Γ 2 0 numFun :=
  ⟨growth_slow num_diff slow_num,fun _ hg => num_transform (hΓ hg)⟩

theorem square_scalar (hΓ : Γ ≤ Gamma 4) : Scalar Γ 2 0 denFun :=
  ⟨growth_slow den_diff slow_denFun,fun _ hg => den_transform (hΓ hg)⟩

theorem moved_den_scalar (hw : 0 < w) (hq : 0 < q) (j : ℕ) (hΓ : Γ ≤ Gamma (4*q^2*w)) :
    Scalar Γ 2 0 (denFun ∘ localMove w q j) := by
  have he : Represents w 0 (moved q j P) (restrictH (denFun ∘ localMove w q j)) := moved_P hw _ _
  refine (scalar_of (growth_slow (fun z hz => (he.fourier hw).holo hz) ?_)
    (local_invariant hw hq j (square_scalar le_rfl).invariant)).narrow hΓ
  intro g
  simpa only [Complex.ofReal_zero,add_zero,comp_apply,denFun,thetaSquare] using
    ((slow_translate hw g q j 0).pow 2).pow 2

theorem moved_num_scalar (hw : 0 < w) (hq : 0 < q) (j : ℕ) (hΓ : Γ ≤ Gamma (4*q^2*w)) :
    Scalar Γ 2 0 (numFun ∘ localMove w q j) := by
  have he : Represents w 0 (moved q j Q) (restrictH (numFun ∘ localMove w q j)) := moved_Q hw _ _
  refine (scalar_of (growth_slow (fun z hz => (he.fourier hw).holo hz) ?_)
    (local_invariant hw hq j (ratio_scalar le_rfl).invariant)).narrow hΓ
  intro g
  have h := (((slow_translate hw g q j 0).pow 2).pow 2).sub
    (((slow_translate hw g q j 1).pow 2).pow 2)
  simpa only [Complex.ofReal_zero,Complex.ofReal_one,add_zero,comp_apply,numFun,nextSquare,
    thetaSquare,div_eq_mul_inv,mul_comm] using h.scale (16:ℂ)⁻¹

end FrameSpan
end MockCoefficients
