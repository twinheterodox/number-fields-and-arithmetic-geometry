module

public import MockCoefficients.FrameLayers

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace FrameSpan
open Finset Function
open scoped Classical

open Arcs Jet Monodromy Wronskian UpperHalfPlane CongruenceSubgroup PowerSeries
open scoped Matrix MatrixGroups Modular ModularForm
variable {Γ : Subgroup Change} {w b a d h k l r s : ℕ}
variable {f g : PowerSeries ℂ}

def Class (Γ : Subgroup Change) (w d k b r : ℕ) (f : PowerSeries ℂ) :=
  ∃ F, Layers Γ w k b r F ∧ Represents w d f (restrictH F)

theorem Layers.scalar {F : ℂ → ℂ} (h : Layers Γ w k b 0 F) : Scalar Γ k b F := by
  induction h with
  | @basis i l f hf hi he =>
    have hi' : i = 0 := by omega
    subst i
    simp only [Nat.mul_zero,Nat.add_zero] at he
    subst k
    rw [show layer w 0 f = f by funext z; simp [layer]]
    exact hf
  | add _ _ hf hg => exact hf.add hg

theorem Class.of_scalar {F : ℂ → ℂ} (h : Scalar Γ k b F)
    (he : Represents w d f (restrictH F)) : Class Γ w d k b 0 f :=
  ⟨F,h.layers w 0,he⟩

theorem Class.raise (h : Class Γ w d k a r f) (hb : a ≤ b) (hs : r ≤ s) :
    Class Γ w d k b s f := by
  obtain ⟨F,hF,he⟩ := h
  exact ⟨F,hF.raise hb hs,he⟩

theorem Class.add (hf : Class Γ w d k b r f) (hg : Class Γ w d k b r g) :
    Class Γ w d k b r (f+g) := by
  obtain ⟨F,hF,he⟩ := hf
  obtain ⟨G,hG,hd⟩ := hg
  exact ⟨_,hF.add hG,he.add hd⟩

theorem Class.sub (hf : Class Γ w d k b r f) (hg : Class Γ w d k b r g) :
    Class Γ w d k b r (f-g) := by
  obtain ⟨F,hF,he⟩ := hf
  obtain ⟨G,hG,hd⟩ := hg
  exact ⟨_,hF.sub hG,he.sub hd⟩

theorem Class.scale (hf : Class Γ w d k b r f) (c : ℂ) :
    Class Γ w d k b r (c • f) := by
  obtain ⟨F,hF,he⟩ := hf
  exact ⟨_,hF.scale c,he.scale c⟩

theorem Class.mul (hf : Class Γ w d k a r f) (hg : Class Γ w h l b s g) :
    Class Γ w (d+h) (k+l) (a+b) (r+s) (f*g) := by
  obtain ⟨F,hF,he⟩ := hf
  obtain ⟨G,hG,hd⟩ := hg
  exact ⟨_,hF.mul hG,he.mul hd⟩

theorem class_one (Γ : Subgroup Change) (w : ℕ) : Class Γ w 0 0 0 0 1 :=
  .of_scalar (scalar_const Γ 1) (represents_one w)

theorem class_zero (Γ : Subgroup Change) (w d k b r : ℕ) : Class Γ w d k b r 0 := by
  refine ⟨_,(scalar_zero Γ k b).layers w r,fun z => ?_⟩
  simp [restrictH]

theorem Class.pow (hf : Class Γ w d k b r f) (n : ℕ) :
    Class Γ w (d*n) (k*n) (b*n) (r*n) (f^n) := by
  induction n with
  | zero => simpa using class_one Γ w
  | succ n ih =>
    simp only [pow_succ,Nat.mul_succ]
    exact ih.mul hf

end FrameSpan
end MockCoefficients
