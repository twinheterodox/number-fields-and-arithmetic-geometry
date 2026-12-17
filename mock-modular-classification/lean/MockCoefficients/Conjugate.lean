module

public import MockCoefficients.PolarCusp

@[expose] public section
noncomputable section
namespace MockCoefficients
open Function


namespace Coordinates
open Complex Arcs
open UpperHalfPlane hiding I
open scoped Matrix MatrixGroups Modular ModularForm Classical

open CongruenceSubgroup

/-- The conjugating affine map sends the action of s to that of g
with identical automorphy factor. -/
def Intertwines (a b : ℚ) (s g : Change) : Prop :=
  (g 0 0:ℚ) * a = a * s 0 0 + b * s 1 0 ∧
  (g 0 0:ℚ) * b + g 0 1 = a * s 0 1 + b * s 1 1 ∧
  (g 1 0:ℚ) * a = s 1 0 ∧ (g 1 0:ℚ) * b + g 1 1 = s 1 1

variable {a b : ℚ} {s g : Change}

theorem Intertwines.factor (h : Intertwines a b s g) (ha : 0 < a) (z : ℍ) :
    UpperHalfPlane.denom g (move ha b z) = UpperHalfPlane.denom s z := by
  rw [ModularGroup.denom_apply,ModularGroup.denom_apply]
  have h₁ := congrArg ((↑) : ℚ → ℂ) h.2.2.1
  have h₂ := congrArg ((↑) : ℚ → ℂ) h.2.2.2
  change (g 1 0:ℂ) * affine a b z + g 1 1 = _
  unfold affine
  push_cast at h₁ h₂
  linear_combination (z:ℂ) * h₁ + h₂

theorem Intertwines.action (h : Intertwines a b s g) (ha : 0 < a) (z : ℍ) :
    g • move ha b z = move ha b (s • z) := by
  apply UpperHalfPlane.ext
  apply mul_right_cancel₀ (denom_ne_zero s z)
  rw [← h.factor ha z,numerator,h.factor ha z]
  have h₁ := congrArg ((↑) : ℚ → ℂ) h.1
  have h₂ := congrArg ((↑) : ℚ → ℂ) h.2.1
  have h₃ := numerator s z
  rw [ModularGroup.denom_apply] at h₃ ⊢
  change (g 0 0:ℂ) * affine a b z + g 0 1 = affine a b (s • z : ℍ) * _
  unfold affine
  push_cast at h₁ h₂
  linear_combination (z:ℂ) * h₁ + h₂ - (a:ℂ)*h₃

theorem Intertwines.slash (h : Intertwines a b s g) (ha : 0 < a)
    (F : ℍ → ℂ) (k : ℤ) :
    (F ∘ move ha b) ∣[k] s = (F ∣[k] g) ∘ move ha b := by
  funext z
  rw [comp_apply,ModularForm.SL_slash_apply,ModularForm.SL_slash_apply,
    comp_apply,h.action ha,h.factor ha]

theorem reduce_one {N : ℕ} {x : ℤ} (hx : (x:ZMod (N^2)) = 1) :
    (x:ZMod N) = 1 := by
  have h : ((x-1:ℤ):ZMod (N^2)) = 0 := by simp [hx]
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
  rw [Nat.cast_pow] at hd
  have hh : (N:ℤ) ∣ x - 1 := dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) hd
  simpa [sub_eq_zero] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hh

end Coordinates

end MockCoefficients
