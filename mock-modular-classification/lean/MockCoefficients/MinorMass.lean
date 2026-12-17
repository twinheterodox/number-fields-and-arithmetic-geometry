module

public import MockCoefficients.MinorExpansion

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Minors
open Finset Function Matrix Module
open scoped Classical

open PowerSeries
variable {K : Type} [Field K] {σ : K →+* ℂ} {ρ : ℂ} {f g : PowerSeries K} {U V : ℝ}

def size (σ : K →+* ℂ) (ρ : ℂ) (f : PowerSeries K) (n : ℕ) : ℝ :=
  ‖σ (coeff n f) * ρ ^ n‖

def Mass (σ : K →+* ℂ) (ρ : ℂ) (f : PowerSeries K) (U : ℝ) :=
  Summable (size σ ρ f) ∧ ∑' n, size σ ρ f n ≤ U

theorem size_nonneg (σ : K →+* ℂ) (ρ : ℂ) (f : PowerSeries K) (n : ℕ) :
    0 ≤ size σ ρ f n := norm_nonneg _

theorem Mass.coefficient (hf : Mass σ ρ f U) (n : ℕ) :
    ‖σ (coeff n f)‖ * ‖ρ‖ ^ n ≤ U := by
  have he := (hf.1.le_tsum n (fun j _ => size_nonneg σ ρ f j)).trans hf.2
  simpa only [size,norm_mul,norm_pow] using he

theorem Mass.mono (hf : Mass σ ρ f U) (h : U ≤ V) : Mass σ ρ f V :=
  ⟨hf.1,hf.2.trans h⟩

theorem Mass.nonneg (hf : Mass σ ρ f U) : 0 ≤ U :=
  (tsum_nonneg (size_nonneg _ _ _)).trans hf.2

theorem size_product (σ : K →+* ℂ) (ρ : ℂ) (f g : PowerSeries K) (n : ℕ) :
    size σ ρ (f*g) n ≤ ∑ ij ∈ antidiagonal n, size σ ρ f ij.1 * size σ ρ g ij.2 := by
  unfold size
  rw [coeff_mul,map_sum,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  apply Finset.sum_congr rfl
  intro ij h
  rw [← norm_mul,map_mul,← Finset.mem_antidiagonal.mp h,pow_add,mul_mul_mul_comm]

theorem Mass.mul (hf : Mass σ ρ f U) (hg : Mass σ ρ g V) : Mass σ ρ (f*g) (U*V) := by
  have hs := Summable.mul_of_nonneg hf.1 hg.1 (size_nonneg _ _ _) (size_nonneg _ _ _)
  have he := summable_sum_mul_antidiagonal_of_summable_mul hs
  have ht := he.of_nonneg_of_le (size_nonneg σ ρ (f*g)) (size_product σ ρ f g)
  refine ⟨ht,(ht.tsum_le_tsum (size_product σ ρ f g) he).trans ?_⟩
  rw [← hf.1.tsum_mul_tsum_eq_tsum_sum_antidiagonal hg.1 hs]
  exact mul_le_mul hf.2 hg.2 (tsum_nonneg (size_nonneg _ _ _)) hf.nonneg

theorem mass_one (σ : K →+* ℂ) (ρ : ℂ) : Mass σ ρ 1 1 := by
  have he : HasSum (size σ ρ 1) 1 := by
    refine (hasSum_ite_eq (0:ℕ) (1:ℝ)).congr_fun ?_
    intro n
    by_cases hn : n = 0 <;> simp [size,coeff_one,hn]
  exact ⟨he.summable,he.tsum_eq.le⟩

theorem Mass.pow (hf : Mass σ ρ f U) (j : ℕ) : Mass σ ρ (f^j) (U^j) := by
  induction j with
  | zero => rw [pow_zero,pow_zero]; exact mass_one _ _
  | succ j ih => rw [pow_succ,pow_succ]; exact ih.mul hf

end Minors
end MockCoefficients
