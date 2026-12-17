module

public import MockCoefficients.WronskianCharacter

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Wronskian
open Finset Function
open scoped Classical

open Arcs Jet Matrix UpperHalfPlane
open scoped Matrix MatrixGroups Modular ModularForm
variable {n : ℕ} {f : Fin n → ℂ → ℂ}

theorem invariant_power {k : ℤ} {F : ℍ → ℂ} (hne : F ≠ 0)
    (c : Change → ℂ) (hc : ∀ g, F ∣[k] g = c g • F) (g : Change) :
    (F^12) ∣[(12:ℤ)*k] g = F^12 := by
  change (F^12) ∣[((12:ℕ):ℤ)*k] g = F^12
  rw [ModularForm.pow_slash_SL2 12 k g F,hc,smul_pow,character_of_factors hne c hc,one_smul]

theorem determinant_ne (hf : ∀ i, AnalyticOnNhd ℂ (f i) upper) (h : Independent upper f) :
    restrictH (determinant f) ≠ 0 := by
  have hu : upper.Nonempty := ⟨Complex.I,by simp [upper]⟩
  have hc : IsPreconnected upper := (convex_halfSpace_im_gt 0).isPreconnected
  obtain ⟨z,hz,he⟩ := determinant_nonzero hu upper_open hc hf h
  exact fun H => he (congrFun H (⟨z,hz⟩ : ℍ))

theorem determinant_slash (hf : ∀ i, AnalyticOnNhd ℂ (f i) upper) (k : ℕ)
    (g : Change) (A : Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ i, restrictH (f i) ∣[(k:ℤ)] g = restrictH (combine f A i)) :
    restrictH (determinant f) ∣[(degree n k : ℤ)] g = A.det • restrictH (determinant f) := by
  have he (i) (z) (hz : z ∈ upper) :
      actionFactor g k z * f i (mob g z) = combine f A i z := by
    let τ : ℍ := ⟨z,hz⟩
    change actionFactor g k τ * f i (mob g τ) = combine f A i τ
    rw [actionFactor,den_eq,mob_eq,mul_comm]
    have ht := congrFun (h i) τ
    rwa [ModularForm.SL_slash_apply,_root_.zpow_neg,zpow_natCast] at ht
  funext z
  have hd := modular_det hf g k A he z
  rw [actionFactor,den_eq,mob_eq,mul_comm,mul_comm (determinant f z)] at hd
  rw [ModularForm.SL_slash_apply,_root_.zpow_neg,zpow_natCast]
  exact hd

theorem full_level (hf : ∀ i, AnalyticOnNhd ℂ (f i) upper) (hi : Independent upper f) (k : ℕ)
    (h : ∀ g : Change, ∃ A : Matrix (Fin n) (Fin n) ℂ,
      ∀ i, restrictH (f i) ∣[(k:ℤ)] g = restrictH (combine f A i)) (g : Change) :
    (restrictH (determinant f)^12) ∣[(12:ℤ)*(degree n k : ℤ)] g =
      restrictH (determinant f)^12 := by
  choose A hA using h
  exact invariant_power (determinant_ne hf hi) (fun γ => (A γ).det)
    (fun γ => determinant_slash hf k γ (A γ) (hA γ)) g

end Wronskian
end MockCoefficients
