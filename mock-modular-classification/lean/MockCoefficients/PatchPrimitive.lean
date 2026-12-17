module

public import MockCoefficients.PrimitiveUpper

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Jet
open Complex Projection Filter Function
open scoped ComplexConjugate Topology ContDiff Classical

open UpperHalfPlane hiding I
open Arcs Coordinates Finset
open scoped Modular ModularForm

variable {M r q w d : ℕ} {F G : ℂ → ℂ} {z : ℂ}

open Metric

theorem match_primitives {U : Set ℂ} (ho : IsOpen U) (hc : Convex ℝ U)
    (hi : I ∈ U) (hz : z ∈ U) {f g : ℂ → ℂ}
    (hf : ∀ u ∈ U, HasDerivAt f (F u) u)
    (hg : ∀ u ∈ U, HasDerivAt g (F u) u) :
    f z - f I = g z - g I := by
  have hd (u) (hu : u ∈ U) : HasDerivAt (fun x => f x - g x) 0 u := by
    have hu₁ := (hf u hu).sub (hg u hu)
    rw [sub_self] at hu₁
    exact hu₁
  have he := ho.is_const_of_deriv_eq_zero hc.isPreconnected
    (f := fun x => f x - g x)
    (fun u hu => (hd u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (hd u hu).deriv) hz hi
  change f z - g z = f I - g I at he
  linear_combination he

theorem upper_primitive (hf : DifferentiableOn ℂ F upper) : IsExactOn F upper := by
  choose g hg using fun t => (hf.mono (highDisk_sub t)).isExactOn_ball
  let t (u : ℂ) := if hu : u ∈ upper then (highDisk_cover hu).choose else 0
  have ht (u : ℂ) (hu : u ∈ upper) : u ∈ highDisk (t u) ∧ I ∈ highDisk (t u) := by
    simpa [t,hu] using (highDisk_cover hu).choose_spec
  refine ⟨fun u => g (t u) u - g (t u) I,?_⟩
  intro u hu
  obtain ⟨h₁,h₂⟩ := ht u hu
  refine ((hg (t u) u h₁).sub_const (g (t u) I)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ball.mem_nhds h₁] with v hv
  obtain ⟨h₃,h₄⟩ := ht v (highDisk_sub _ hv)
  exact match_primitives (F := F) (U := highDisk (t v) ∩ highDisk (t u))
    (isOpen_ball.inter isOpen_ball) ((convex_ball _ _).inter (convex_ball _ _))
    ⟨h₄,h₂⟩ ⟨h₃,hv⟩ (fun x hx => hg _ x hx.1) (fun x hx => hg _ x hx.2)

end Jet
end MockCoefficients
