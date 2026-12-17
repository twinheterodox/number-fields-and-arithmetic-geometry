module

public import MockCoefficients.MinorMass

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Minors
open Finset Function Matrix Module
open scoped Classical

open PowerSeries
variable {K Z : Type} [Field K] {σ : K →+* ℂ} {t : Z → ℂ} {ρ : ℂ}
variable {f g : PowerSeries K} {F G : Z → ℂ} {U V : ℝ}

theorem Expands.sub (hf : Expands σ t f F) (hg : Expands σ t g G) :
    Expands σ t (f-g) (fun z => F z - G z) := by
  intro z
  refine ((hf z).sub (hg z)).congr_fun ?_
  intro n
  rw [map_sub,map_sub,sub_mul]

theorem Expands.scale (hf : Expands σ t f F) (c : K) :
    Expands σ t (c • f) (fun z => σ c * F z) := by
  intro z
  refine ((hf z).mul_left (σ c)).congr_fun ?_
  intro n
  rw [map_smul,smul_eq_mul,map_mul,mul_assoc]

theorem Mass.sub (hf : Mass σ ρ f U) (hg : Mass σ ρ g V) : Mass σ ρ (f-g) (U+V) := by
  have he (n : ℕ) : size σ ρ (f-g) n ≤ (size σ ρ f + size σ ρ g) n := by
    rw [size,map_sub,map_sub,sub_mul]
    exact norm_sub_le _ _
  have hs := hf.1.add hg.1
  have ht := hs.of_nonneg_of_le (size_nonneg _ _ _) he
  refine ⟨ht,(ht.tsum_le_tsum he hs).trans ?_⟩
  simp only [Pi.add_apply,hf.1.tsum_add hg.1]
  exact add_le_add hf.2 hg.2

theorem Mass.scale (hf : Mass σ ρ f U) (c : K) : Mass σ ρ (c • f) (‖σ c‖ * U) := by
  have he : size σ ρ (c • f) = fun n => ‖σ c‖ * size σ ρ f n := by
    funext n
    rw [size,map_smul,smul_eq_mul,map_mul,mul_assoc,norm_mul]
    rfl
  rw [Mass,he]
  exact ⟨hf.1.mul_left _,by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left hf.2 (norm_nonneg _)⟩

end Minors
end MockCoefficients
