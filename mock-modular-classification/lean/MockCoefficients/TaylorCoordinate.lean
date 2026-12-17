module

public import MockCoefficients.TaylorScale
public import Mathlib.RingTheory.PowerSeries.Inverse

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Minors
open Finset Function Matrix Module
open scoped Classical

open PowerSeries Monodromy
variable {K : Type} [Field K]

theorem integral_series {f : PowerSeries K} (h : ∀ n, Cleared n 1 f) :
    ∃ g, PowerSeries.map (forgetIntegral K) g = f := by
  have hc (n : ℕ) : IsIntegral ℤ (coeff n f) := by
    have ht := h n n le_rfl
    rwa [Nat.cast_one,one_mul] at ht
  refine ⟨PowerSeries.mk (fun n => ⟨_,hc n⟩),?_⟩
  ext n
  rw [coeff_map,coeff_mk]
  rfl

theorem lift_unit {f : PowerSeries K} (h : ∀ n, Cleared n 1 f) (hf : constantCoeff f = 1) :
    ∃ v : (PowerSeries (IntegralPart K))ˣ, constantCoeff v.val = 1 ∧
      PowerSeries.map (forgetIntegral K) v.val = f := by
  obtain ⟨g,rfl⟩ := integral_series h
  have hg : constantCoeff g = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply,coeff_map] at hf
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact Subtype.ext hf
  have hu := isUnit_iff_constantCoeff.mpr (show IsUnit (constantCoeff g) by rw [hg]; exact isUnit_one)
  exact ⟨hu.unit,hg,rfl⟩

theorem theta_constant (K : Type) [Field K] :
    constantCoeff (thetaSeries K) = 1 ∧ constantCoeff (signedSeries K) = 1 := by
  simp [← coeff_zero_eq_constantCoeff_apply,thetaSeries,signedSeries,thetaCoeff]

theorem numerator_leading (K : Type) [Field K] [CharZero K] :
    constantCoeff (numerator K) = 0 ∧ coeff 1 (numerator K) = 1 := by
  obtain ⟨h₁,h₂⟩ := theta_constant K
  have ht : thetaCoeff 1 = 2 := by simpa using theta_coeff_sq 1
  have hθ : coeff 1 (thetaSeries K) = 2 := by simp [thetaSeries,ht]
  have hσ : coeff 1 (signedSeries K) = -2 := by simp [signedSeries,ht]
  rw [numerator,PowerSeries.smul_eq_C_mul,map_mul,constantCoeff_C,map_sub,map_pow,map_pow,h₁,h₂,
    coeff_C_mul,map_sub,coeff_one_pow,coeff_one_pow,hθ,hσ,h₁,h₂]
  norm_num

theorem coordinate_unit (K : Type) [Field K] [CharZero K] :
    ∃ v : (PowerSeries (IntegralPart K))ˣ, constantCoeff v.val = 1 ∧
      X * PowerSeries.map (forgetIntegral K) v.val * thetaSeries K ^ 4 = numerator K := by
  let g := PowerSeries.mk fun n => coeff (n+1) (numerator K)
  have hg : ∀ n, Cleared n 1 g := by
    intro n i hi
    unfold g
    rw [coeff_mk]
    exact numerator_integral K (n+1) (i+1) (Nat.add_le_add_right hi 1)
  have hg₀ : constantCoeff g = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact (coeff_mk 0 _).trans (numerator_leading K).2
  obtain ⟨u,hu,heu⟩ := lift_unit hg hg₀
  obtain ⟨b,hb,heb⟩ := lift_unit (f := thetaSeries K ^ 4) (fun n => theta_power K n 4)
    (by rw [map_pow,(theta_constant K).1,one_pow])
  refine ⟨u*b⁻¹,?_,?_⟩
  · have hi : constantCoeff (b⁻¹).val = 1 := by
      have hi := congrArg (constantCoeff (R := IntegralPart K)) (Units.mul_inv b)
      rwa [map_mul,hb,one_mul,map_one] at hi
    rw [Units.val_mul,map_mul,hu,hi,one_mul]
  rw [← heb,Units.val_mul,mul_assoc X,← map_mul,mul_assoc,Units.inv_mul,
    mul_one,heu]
  have he := eq_X_mul_shift_add_const (numerator K)
  rw [(numerator_leading K).1,map_zero,add_zero] at he
  exact he.symm

end Minors
end MockCoefficients
