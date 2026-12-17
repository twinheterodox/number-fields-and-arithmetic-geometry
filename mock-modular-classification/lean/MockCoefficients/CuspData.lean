module

public import MockCoefficients.RateGap
public import Mathlib.NumberTheory.ModularForms.Bounds

@[expose] public section
noncomputable section
namespace MockCoefficients
open Function


namespace Arcs
open Complex Filter MeasureTheory Set
open UpperHalfPlane hiding I
open scoped Matrix Modular MatrixGroups ModularForm Topology Classical

abbrev Change := SL(2, ℤ)
abbrev Chart := {g : Change // g 1 0 ≠ 0}

def restrictH (H : ℂ → ℂ) (z : ℍ) := H z
def atCusp (k : ℕ) (H : ℂ → ℂ) (g : Change) := (restrictH H) ∣[(k:ℤ)] g⁻¹
def trim (k : ℕ) (H : ℂ → ℂ) (g : Change) (μ : ℝ) (z : ℍ) :=
  atCusp k H g z * Complex.exp (I * μ * (z:ℂ))

variable {H : ℂ → ℂ} {k : ℕ}

theorem atCusp_apply (g : Change) (z : ℍ) :
    atCusp k H g (g • z) = H z * UpperHalfPlane.denom g z ^ k := by
  have e : (atCusp k H g) ∣[(k:ℤ)] g = restrictH H := by
    rw [atCusp,← SlashAction.slash_mul,inv_mul_cancel,SlashAction.slash_one]
  have ht := congrFun e z
  rw [ModularForm.SL_slash_apply,zpow_neg,zpow_natCast,← div_eq_mul_inv] at ht
  exact (div_eq_iff (pow_ne_zero k (denom_ne_zero g z))).mp ht

theorem atCusp_cont (h : Continuous (restrictH H)) (g : Change) :
    Continuous (atCusp k H g) := by
  have he : atCusp k H g = fun z =>
      restrictH H (g⁻¹ • z) * (UpperHalfPlane.denom (g⁻¹ : Change) z ^ k)⁻¹ := by
    funext z
    rw [atCusp,ModularForm.SL_slash_apply,zpow_neg,zpow_natCast]
  rw [he]
  have hc : Continuous (fun z : ℍ => (g⁻¹ : Change) • z) :=
    continuous_const_smul ((g⁻¹ : Change) : GL (Fin 2) ℝ)
  refine (h.comp hc).mul
    (Continuous.inv₀ (Continuous.pow ?_ k) fun z => pow_ne_zero _ (denom_ne_zero _ z))
  simp_rw [ModularGroup.denom_apply]
  fun_prop

/-- Pole rates include the factor 2π and the inverse local period.
After multiplication by the local parameter to the pole order,
the slash transform has a finite limit. -/
structure CuspData (k : ℕ) (H : ℂ → ℂ) where
  continuous : Continuous (restrictH H)
  orbit : (range (atCusp k H)).Finite
  μ : Change → ℝ
  nn : ∀ g, 0 ≤ μ g
  finite : (range μ).Finite
  a : Change → ℂ
  leading : ∀ g, 0 < μ g → a g ≠ 0
  tends : ∀ g, Tendsto (trim k H g (μ g)) atImInfty (𝓝 (a g))
  pole : ∃ g : Chart, 0 < μ g.val

namespace CuspData
variable (D : CuspData k H)

def data : Charts Chart where
  c g := g.val 1 0
  d g := g.val 1 1
  μ g := D.μ g.val
  nc g := g.property
  nn g := D.nn g.val
  finite := D.finite.subset (range_comp_subset_range (fun g : Chart => g.val) D.μ)
  pole := D.pole

end CuspData
end Arcs

end MockCoefficients
