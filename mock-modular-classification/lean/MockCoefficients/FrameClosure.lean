module

public import MockCoefficients.FrameRaising

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace FrameSpan
open Finset Function
open scoped Classical

open Arcs Jet Wronskian Monodromy UpperHalfPlane CongruenceSubgroup
open scoped Matrix MatrixGroups Modular ModularForm
variable {Γ : Subgroup Change} {w b k r : ℕ} {f : ℂ → ℂ}

theorem Layers.raising (h : Layers Γ w k b r f) (hΓ : Γ ≤ Gamma 4) :
    ∃ g, Layers Γ w (k+3) b r g ∧ ∀ z ∈ upper, FrameSpan.raising w k r f z = g z := by
  induction h with
  | @basis i l f hf hi he =>
    subst k
    refine ⟨_,((Layers.basis (hf.covariant hΓ w) hi
      (show l+3+3*i = l+3*i+3 by omega)).add (lower_layer hf hΓ w hi)).add
        (upper_layer hf w hi),fun z hz => ?_⟩
    exact layer_formula hf w i r hz
  | @add f g hf hg ih ig =>
    obtain ⟨u,hu,he⟩ := ih
    obtain ⟨v,hv,hd⟩ := ig
    refine ⟨_,hu.add hv,fun z hz => ?_⟩
    rw [← he z hz,← hd z hz,FrameSpan.raising,FrameSpan.raising,FrameSpan.raising,delta,
      delta,delta]
    have hx : deriv (fun z => f z + g z) z = deriv f z + deriv g z :=
      ((hf.holo z hz).differentiableAt.hasDerivAt.add
        (hg.holo z hz).differentiableAt.hasDerivAt).deriv
    rw [hx]
    ring

end FrameSpan
end MockCoefficients
