module

public import MockCoefficients.CuspDirect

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

open CongruenceSubgroup
variable {ι : Type} [Fintype ι]

def comparisonScalar (r : ℕ) := -amp r / bolScale r

theorem comparisonScalar_ne (r : ℕ) : comparisonScalar r ≠ 0 :=
  div_ne_zero (neg_ne_zero.mpr (amp_ne r)) (bolScale_ne r)

/-- The normalized anti vector is expressed in the transported
algebraic basis. The multiplier is allowed to be transcendental. -/
def AntiLines (u s : ι → CuspSpace M r) (v : ι → Coh M r) (β t : ι → ℂ) :=
  ∀ i, t i ≠ 0 ∧ v i + β i • positiveClass M r (u i) = t i • negativeClass M r (s i)

def cuspCorrection (u : ι → CuspSpace M r) (μ l β : ι → ℂ) :=
  ∑ i, (l i * β i - μ i) • u i

def shadowCoordinate (r : ℕ) (l t : ι → ℂ) (i : ι) :=
  conj ((comparisonScalar r)⁻¹ * (l i * t i))

def cuspShadowSum (s : ι → CuspSpace M r) (l t : ι → ℂ) :=
  ∑ i, shadowCoordinate r l t i • s i

variable {u s : ι → CuspSpace M r} {v : ι → Coh M r} {μ l β t : ι → ℂ}

omit [Fintype ι] in
theorem AntiLines.support (h : AntiLines u s v β t) (l : ι → ℂ) (i : ι) :
    shadowCoordinate r l t i ≠ 0 ↔ l i ≠ 0 := by
  simp [shadowCoordinate,(h i).1,comparisonScalar_ne r]

omit [Fintype ι] in
theorem AntiLines.at_coordinate (h : AntiLines u s v β t) (μ l : ι → ℂ) (i : ι) :
    (μ i • positiveClass M r (u i) + l i • v i) +
      (l i * β i - μ i) • positiveClass M r (u i) =
    comparisonScalar r • (conj (shadowCoordinate r l t i) • negativeClass M r (s i)) := by
  rw [shadowCoordinate,starRingEnd_self_apply,← mul_smul,
    mul_inv_cancel_left₀ (comparisonScalar_ne _),mul_smul,← (h i).2,
    smul_add,← mul_smul,sub_smul]
  abel

theorem AntiLines.corrected (h : AntiLines u s v β t) {B : Coh M r}
    (hb : B = ∑ i, (μ i • positiveClass M r (u i) + l i • v i)) :
    B + positiveClass M r (cuspCorrection u μ l β) =
      comparisonScalar r • negativeClass M r (cuspShadowSum s l t) := by
  rw [hb,cuspCorrection,cuspShadowSum,map_sum,map_sum,← sum_add_distrib,Finset.smul_sum]
  refine sum_congr rfl (fun i _ => ?_)
  rw [map_smul,map_smulₛₗ]
  exact h.at_coordinate μ l i

/-- Equation for the correction and the actual shadow. Neither the
coordinates of the shadow nor their support are supplied as hypotheses. -/
theorem Maass.correction_and_shadow [NeZero M] (hm : Maass M r F G)
    (hi : ∀ γ ∈ Gamma1 M, restrictH F ∣[-(r:ℤ)] γ = restrictH F)
    {b : ℍ → ℂ} {g : CuspSpace M r}
    (he : restrictH (bol r F) = b + (g : ℍ → ℂ))
    (h : AntiLines u s v β t)
    (hb : classAt (Gamma1 M) r b = ∑ i, (μ i • positiveClass M r (u i) + l i • v i)) :
    g = cuspCorrection u μ l β ∧ restrictH G = (cuspShadowSum s l t : ℍ → ℂ) ∧
      (∀ i, shadowCoordinate r l t i ≠ 0 ↔ l i ≠ 0) := by
  obtain ⟨g',hg'⟩ := Arithmetic.shadow_at_gamma1 hm hi
  have hx : classAt (Gamma1 M) r b + positiveClass M r g =
      comparisonScalar r • negativeClass M r g' := by
    rw [negativeClass_eq hg'.symm]
    exact (hm.split_class hi he).1
  have hy := h.corrected hb
  have hz : positiveClass M r g +
      negativeClass M r (conj (comparisonScalar r) • cuspShadowSum s l t) =
      positiveClass M r (cuspCorrection u μ l β) +
      negativeClass M r (conj (comparisonScalar r) • g') := by
    rw [map_smulₛₗ,map_smulₛₗ,starRingEnd_self_apply,← hx,← hy]
    abel
  obtain ⟨ha,hd⟩ := cusp_unique hz
  have hk : cuspShadowSum s l t = g' := smul_right_injective _
    (show conj (comparisonScalar r) ≠ 0 by simpa using comparisonScalar_ne r) hd
  exact ⟨ha,by rw [hk,hg'],h.support l⟩

end Jet
end MockCoefficients
