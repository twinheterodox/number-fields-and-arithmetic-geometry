module

public import MockCoefficients.FrameCurvature

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace FrameSpan
open Finset Function
open scoped Classical

open Arcs Jet Wronskian Monodromy UpperHalfPlane CongruenceSubgroup
open scoped Matrix MatrixGroups Modular ModularForm
variable {Γ : Subgroup Change} {w a b k l r s i : ℕ} {f g : ℂ → ℂ}

def layer (w i : ℕ) (f : ℂ → ℂ) (z : ℂ) := f z * line w z ^ i

inductive Layers (Γ : Subgroup Change) (w k b r : ℕ) : (ℂ → ℂ) → Prop
  | basis {i l : ℕ} {f : ℂ → ℂ} (h : Scalar Γ l b f) (hi : i ≤ r) (he : l+3*i = k) :
      Layers Γ w k b r (layer w i f)
  | add {f g : ℂ → ℂ} (hf : Layers Γ w k b r f) (hg : Layers Γ w k b r g) :
      Layers Γ w k b r (fun z => f z + g z)

theorem Scalar.layers (h : Scalar Γ k a f) (w r : ℕ) : Layers Γ w k a r f := by
  have he : layer w 0 f = f := by funext z; simp [layer]
  rw [← he]
  exact Layers.basis h (Nat.zero_le _) (by simp)

theorem Layers.holo (h : Layers Γ w k b r f) : AnalyticOnNhd ℂ f upper := by
  induction h with
  | basis hf _ _ => exact fun z hz => (hf.holo z hz).mul (((line_growth w).holo z hz).pow _)
  | add _ _ hf hg => exact fun z hz => (hf z hz).add (hg z hz)

theorem Layers.raise (h : Layers Γ w k a r f) (hb : a ≤ b) (hs : r ≤ s) :
    Layers Γ w k b s f := by
  induction h with
  | basis hf hi he => exact .basis (hf.raise hb) (hi.trans hs) he
  | add _ _ hf hg => exact hf.add hg

theorem Layers.scale (h : Layers Γ w k a r f) (c : ℂ) :
    Layers Γ w k a r (fun z => c * f z) := by
  induction h with
  | @basis i l f hf hi he =>
    have e : (fun z => c * layer w i f z) = layer w i (fun z => c*f z) := by
      funext z
      rw [layer,layer,mul_assoc]
    rw [e]
    exact .basis (hf.scale c) hi he
  | add _ _ hf hg =>
    simp only [mul_add]
    exact hf.add hg

theorem Layers.sub (h : Layers Γ w k a r f) (h' : Layers Γ w k a r g) :
    Layers Γ w k a r (fun z => f z - g z) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using h.add (h'.scale (-1))

theorem Layers.mul (h : Layers Γ w k a r f) (h' : Layers Γ w l b s g) :
    Layers Γ w (k+l) (a+b) (r+s) (fun z => f z * g z) := by
  induction h with
  | add _ _ hf hg =>
    simp only [add_mul]
    exact hf.add hg
  | @basis i u f hf hi he =>
    induction h' with
    | add _ _ ht hu =>
      simp only [mul_add]
      exact ht.add hu
    | @basis j v g hg hj ht =>
      have e : (fun z => layer w i f z * layer w j g z) =
          layer w (i+j) (fun z => f z * g z) := by
        funext z
        simp only [layer,pow_add,mul_mul_mul_comm (f z) (line w z ^ i) (g z)]
      rw [e]
      exact .basis (hf.mul hg) (Nat.add_le_add hi hj) (by omega)

end FrameSpan
end MockCoefficients
