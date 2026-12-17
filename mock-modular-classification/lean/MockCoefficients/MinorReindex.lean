module

public import MockCoefficients.MinorMass
public import Mathlib.RingTheory.PowerSeries.Expand

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Minors
open Finset Function Matrix Module
open scoped Classical

open PowerSeries
variable {K Z : Type} [Field K] {σ : K →+* ℂ} {t : Z → ℂ} {ρ : ℂ}
variable {f : PowerSeries K} {F : Z → ℂ} {U : ℝ} {w X D : ℕ}

theorem Expands.reindex (hw : w ≠ 0) (h : Expands σ (fun z => t z ^ w) f F) :
    Expands σ t (PowerSeries.expand w hw f) F := by
  intro z
  have hi : Injective fun n : ℕ => w*n := fun _ _ e => Nat.eq_of_mul_eq_mul_left
    (Nat.pos_of_ne_zero hw) e
  apply (hi.hasSum_iff ?_).mp
  · simpa only [Function.comp_def,coeff_expand_mul,pow_mul] using h z
  · intro n hn
    have hnd : ¬ w ∣ n := by
      rintro ⟨m,rfl⟩
      exact hn ⟨m,rfl⟩
    rw [coeff_expand_of_not_dvd _ _ _ hnd,map_zero,zero_mul]

theorem Mass.reindex (hw : w ≠ 0) (h : Mass σ (ρ^w) f U) :
    Mass σ ρ (PowerSeries.expand w hw f) U := by
  have he : HasSum (size σ ρ (PowerSeries.expand w hw f)) (∑' n, size σ (ρ^w) f n) := by
    have hi : Injective fun n : ℕ => w*n := fun _ _ e => Nat.eq_of_mul_eq_mul_left
      (Nat.pos_of_ne_zero hw) e
    apply (hi.hasSum_iff ?_).mp
    · refine h.1.hasSum.congr_fun (fun n => ?_)
      simp only [size,Function.comp_apply,coeff_expand_mul,pow_mul]
    · intro n hn
      have hnd : ¬ w ∣ n := by
        rintro ⟨m,rfl⟩
        exact hn ⟨m,rfl⟩
      rw [size,coeff_expand_of_not_dvd _ _ _ hnd,map_zero,zero_mul,norm_zero]
  exact ⟨he.summable,he.tsum_eq.trans_le h.2⟩

theorem Cleared.reindex (hw : w ≠ 0) (h : Cleared X D f) :
    Cleared X D (PowerSeries.expand w hw f) := by
  intro n hn
  rw [coeff_expand]
  split
  · exact h _ ((Nat.div_le_self _ _).trans hn)
  · rw [mul_zero]; exact isIntegral_zero

end Minors
end MockCoefficients
