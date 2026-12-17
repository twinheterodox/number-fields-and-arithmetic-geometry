module

public import MockCoefficients.IndexTwo

public import MockCoefficients.BolIdentity

@[expose] public section
noncomputable section
namespace MockCoefficients
open Finset Function


namespace Jet
open Complex Projection Filter
open scoped ComplexConjugate Topology ContDiff Classical

open Arcs
open UpperHalfPlane hiding I
open scoped Matrix MatrixGroups Modular ModularForm

attribute [local instance 2000] MockCoefficients.matrixSize in
def mob (g : Change) := frac (g 0 0) (g 0 1) (g 1 0) (g 1 1)
attribute [local instance 2000] MockCoefficients.matrixSize in
def den (g : Change) := lin (g 1 0) (g 1 1)
def acted (g : Change) (r : ℕ) (F : ℂ → ℂ) :=
  pull (weight (g 1 0) (g 1 1) r) (mob g) F

theorem det_one (g : Change) :
    (g 0 0:ℂ) * g 1 1 - (g 0 1:ℂ) * g 1 0 = 1 := by
  have h := g.det_coe
  rw [Matrix.det_fin_two] at h
  exact_mod_cast h

theorem den_eq (g : Change) (z : ℍ) :
    den g z = UpperHalfPlane.denom g z := by
  rw [ModularGroup.denom_apply]
  rfl

theorem den_ne (g : Change) (z : ℍ) : den g z ≠ 0 := by
  rw [den_eq]
  exact denom_ne_zero _ _

theorem mob_eq (g : Change) (z : ℍ) : mob g z = (g • z : ℍ) := by
  change lin _ _ _ / den g z = _
  rw [div_eq_iff (den_ne g z),den_eq,Coordinates.numerator]
  rfl

theorem acted_eq (g : Change) (r : ℕ) (F : ℂ → ℂ) :
    restrictH (acted g r F) = restrictH F ∣[-(r:ℤ)] g := by
  funext z
  rw [ModularForm.SL_slash_apply,neg_neg,zpow_natCast]
  change den g z ^ r * F (mob g z) = _
  rw [mob_eq,den_eq,mul_comm]
  rfl

variable {F G : ℂ → ℂ} {r : ℕ}

/-- The holomorphic derivative of order r+1 intertwines weight -r with
weight r+2 at every integral cusp representative. -/
theorem WithShadow.bol_slash (h : WithShadow r F G) (g : Change) :
    restrictH (bol r (acted g r F)) = restrictH (bol r F) ∣[((r+2:ℕ):ℤ)] g := by
  funext z
  have hh : ContDiffAt ℝ ∞ F (mob g z) := by
    rw [mob_eq]
    exact h.smooth _ (g • z : ℍ).im_pos
  have he : bol r (acted g r F) z = bol r F (mob g z) / den g z ^ (r+2) :=
    (bol_identity r (det_one g) (den_ne g z) hh).2
  rw [ModularForm.SL_slash_apply,zpow_neg,zpow_natCast]
  rw [mob_eq,den_eq,div_eq_mul_inv] at he
  exact he

theorem acted_same {g : Change} (hinv : restrictH F ∣[-(r:ℤ)] g = restrictH F)
    (z : ℍ) : acted g r F =ᶠ[𝓝 (z:ℂ)] F := by
  have he := (acted_eq g r F).trans hinv
  filter_upwards [upper_open.mem_nhds (show (z:ℂ) ∈ upper from z.im_pos)] with u hu
  exact congrFun he ⟨u,hu⟩

theorem WithShadow.bol_modular (h : WithShadow r F G) {g : Change}
    (hinv : restrictH F ∣[-(r:ℤ)] g = restrictH F) :
    restrictH (bol r F) ∣[((r+2:ℕ):ℤ)] g = restrictH (bol r F) := by
  rw [← h.bol_slash]
  funext z
  exact congrArg (fun x => x / scale^(r+1)) (iter_congr (acted_same hinv z) (r+1)).eq_of_nhds

theorem WithShadow.equivariant (h : WithShadow r F G) {g : Change}
    (hinv : restrictH F ∣[-(r:ℤ)] g = restrictH F) (z : ℍ) (x : ℂ) (hx : den g x ≠ 0) :
    den g x ^ r * sectionAt F r (mob g x) (g • z : ℍ) = sectionAt F r x z := by
  have hh : ContDiffAt ℝ ∞ F (mob g z) := by
    rw [mob_eq]
    exact h.smooth _ (g • z : ℍ).im_pos
  have he : sectionAt (acted g r F) r x z =
      den g x ^ r * sectionAt F r (mob g x) (mob g z) :=
    (bol_identity r (det_one g) (den_ne g z) hh).1 x hx
  rw [mob_eq g z] at he
  rw [← he]
  refine sum_congr rfl fun i _ => ?_
  rw [term,term,(iter_congr (acted_same hinv z) i).eq_of_nhds]

end Jet

end MockCoefficients
