module

public import MockCoefficients.MinorTruncate
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Minors
open Finset Function Matrix Module
open scoped Classical

open PowerSeries
variable {I K Z : Type} [Field K] {σ : K →+* ℂ} {t : Z → ℂ}
variable {f g : PowerSeries K} {F G : Z → ℂ}

def Expands (σ : K →+* ℂ) (t : Z → ℂ) (f : PowerSeries K) (F : Z → ℂ) :=
  ∀ z, HasSum (fun n => σ (coeff n f) * t z ^ n) (F z)

theorem Expands.mul (hf : Expands σ t f F) (hg : Expands σ t g G) :
    Expands σ t (f*g) (fun z => F z * G z) := by
  intro z
  have h₁ := (hf z).summable.norm
  have h₂ := (hg z).summable.norm
  have he := (summable_norm_sum_mul_antidiagonal_of_summable_norm h₁ h₂).of_norm.hasSum
  rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h₁ h₂,
    (hf z).tsum_eq,(hg z).tsum_eq] at he
  refine he.congr_fun ?_
  intro n
  rw [coeff_mul,map_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ij hij
  have hn := Finset.mem_antidiagonal.mp hij
  rw [map_mul,← hn,pow_add]
  ring

theorem expands_one (σ : K →+* ℂ) (t : Z → ℂ) :
    Expands σ t 1 (fun _ => 1) := by
  intro z
  refine (hasSum_ite_eq (0:ℕ) (1:ℂ)).congr_fun ?_
  intro n
  by_cases hn : n = 0 <;> simp [coeff_one,hn]

theorem Expands.pow (hf : Expands σ t f F) (r : ℕ) :
    Expands σ t (f^r) (fun z => F z ^ r) := by
  induction r with
  | zero => simp only [pow_zero]; exact expands_one _ _
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul hf

theorem expansions_independent [Fintype I] {A : I → PowerSeries K} {B : I → Z → ℂ}
    (h : ∀ i, Expands σ t (A i) (B i)) (hi : LinearIndependent ℂ B) :
    LinearIndependent K A := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  apply σ.injective
  rw [map_zero]
  apply Fintype.linearIndependent_iff.mp hi (σ ∘ c) _ i
  funext z
  have he := hasSum_sum (s := univ) (fun j _ => (h j z).mul_left (σ (c j)))
  have he' : (fun n => ∑ j, σ (c j) * (σ (coeff n (A j)) * t z ^ n)) = 0 := by
    funext n
    have hz := congrArg σ (congrArg (coeff n) hc)
    simp only [map_sum,map_smul,smul_eq_mul,map_mul,map_zero] at hz
    simp only [← mul_assoc,← Finset.sum_mul,hz,zero_mul,Pi.zero_apply]
  rw [he'] at he
  rw [Finset.sum_apply]
  exact he.unique hasSum_zero

end Minors
end MockCoefficients
