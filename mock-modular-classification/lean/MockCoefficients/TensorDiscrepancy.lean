module

public import MockCoefficients.TensorPrimitive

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
open OAI.NumberTheory.Transcendence.MumfordTate.CForms
open scoped Matrix MatrixGroups
variable {Γ : Subgroup Change}

variable {V : Eichler.Index r → ℂ → ℂ} {γ : Change}

def difference (V : Eichler.Index r → ℂ → ℂ) (γ : Change) (b : Eichler.Index r) (z : ℂ) :=
  V b (mob γ z) - ∑ a, Eichler.rep γ b a * V a z

def discrepancy (V : Eichler.Index r → ℂ → ℂ) (γ : Change) (b : Eichler.Index r) :=
  difference V γ b I

def isBoundary (Γ : Subgroup Change) (c : Change → Eichler.Index r → ℂ) : Prop :=
  ∃ t : Eichler.Index r → ℂ, ∀ γ ∈ Γ, ∀ b, c γ b = t b - ∑ a, Eichler.rep γ b a * t a

theorem slash_tensor (hγ : restrictH F ∣[((r+2:ℕ):ℤ)] γ = restrictH F)
    (b : Eichler.Index r) (u : ℍ) :
    F (mob γ u) * Eichler.weight b (mob γ u) * (den γ u ^ 2)⁻¹ =
      ∑ a, Eichler.rep γ b a * (F u * Eichler.weight a u) := by
  have h := congrFun hγ u
  rw [ModularForm.SL_slash_apply,show ((r+2:ℕ):ℤ) = (r:ℤ)+2 by simp,
    zpow_neg,zpow_add₀ (denom_ne_zero _ _),zpow_natCast,zpow_ofNat] at h
  simp only [restrictH] at h
  simp_rw [mul_left_comm (Eichler.rep γ b _) (F u)]
  rw [← mul_sum,Eichler.weight_transform,mob_eq,den_eq,← h]
  field_simp [denom_ne_zero]

theorem tensorPrimitive.discrepancy_eq (h : tensorPrimitive r F V)
    (hγ : restrictH F ∣[((r+2:ℕ):ℤ)] γ = restrictH F) (b : Eichler.Index r) (u : ℍ) :
    V b (γ • u : ℍ) - ∑ a, Eichler.rep γ b a * V a u = discrepancy V γ b := by
  rw [← mob_eq]
  refine Eichler.upper_const (difference V γ b) ?_ u UpperHalfPlane.I
  intro z
  have hz : mob γ z ∈ upper := by rw [mob_eq]; exact (γ • z : ℍ).im_pos
  have d : HasDerivAt (mob γ) ((den γ z ^ 2)⁻¹) z := frac_deriv (det_one γ) (den_ne γ z)
  have he := ((h b _ hz).comp (z:ℂ) d).sub (HasDerivAt.fun_sum
    (fun a (_ : a ∈ univ) => (h a z z.im_pos).const_mul (Eichler.rep γ b a)))
  rw [slash_tensor hγ,sub_self] at he
  exact he

end Jet
end MockCoefficients
