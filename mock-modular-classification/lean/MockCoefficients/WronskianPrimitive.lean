module

public import MockCoefficients.WronskianIntegral
public import MockCoefficients.WronskianCusp
public import MockCoefficients.TensorPrimitive

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Wronskian
open Finset Function
open scoped Classical

open Arcs Jet Monodromy UpperHalfPlane CongruenceSubgroup
open scoped Matrix MatrixGroups Modular ModularForm
variable {Γ : Subgroup Change} {F H : ℂ → ℂ} {k : ℕ} {B : ℝ}

theorem primitive_growth (hp : scalarPrimitive (Jet.scale • F) H) (hb : 0 ≤ B)
    (hg : ∀ g : Change, OnStrips (-B) (fun z => F (g • z : ℍ))) (g : Change) :
    OnStrips (-(B+1)) (fun z => H (g • z : ℍ)) := by
  have hd (z : ℂ) (hz : z ∈ upper) := (hp z hz).differentiableAt
  have ha := shift_analytic (holo_analytic hd) g
  have he : restrictH (deriv (H ∘ mob g)) = fun z : ℍ =>
      (Jet.scale * F (g • z : ℍ)) * (den g z ^ 2)⁻¹ := by
    funext z
    rw [restrictH,shifted_deriv hd,(hp _ (g • z : ℍ).im_pos).deriv]
    rfl
  have hi : OnStrips 0 (fun z => (den g z ^ 2)⁻¹) := by
    have hh : OnStrips 0 (fun _ => (1:ℂ)) := by
      exact fun _ => ⟨1,0,fun z _ _ => by simp [rate]⟩
    apply hh.dom
    intro z hz
    rw [norm_inv,norm_pow,norm_one]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (lower_den g z hz))
  have ht : OnStrips (-B) (restrictH (deriv (H ∘ mob g))) := by
    rw [he]
    simpa only [add_zero] using ((hg g).scale Jet.scale).mul hi
  have hx : restrictH (H ∘ mob g) = fun z : ℍ => H (g • z : ℍ) := by
    funext z
    simp only [restrictH,Function.comp_apply,mob_eq]
  rw [← hx]
  exact strips_integral (fun u hu => (ha _ hu).differentiableAt) hb ht

theorem primitive_profile (hf : Invariant Γ (k+2) F)
    (hd : ∀ z ∈ upper, DifferentiableAt ℂ F z) (hp : scalarPrimitive (Jet.scale • F) H) :
    ∃ D, Tracked Γ k D H := by
  obtain ⟨V,hv⟩ := all_tensor_primitives (F := Jet.scale • F)
    (fun z hz => ((hd z hz).const_smul Jet.scale).differentiableWithinAt) k
  apply track_primitive hv hp
  intro g hg
  change (Jet.scale • restrictH F) ∣[((k+2:ℕ):ℤ)] g = Jet.scale • restrictH F
  rw [ModularForm.SL_smul_slash,hf g hg]

end Wronskian
end MockCoefficients
