module

public import MockCoefficients.WronskianVanishing

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Wronskian
open Finset Function
open scoped Classical

open Arcs Jet UpperHalfPlane Minors Monodromy PowerSeries
variable {w X e : ℕ} {F : ℍ → ℂ} {I K : Type} [Fintype I] [Field K]

theorem strip_cancel (h : OnStrips ((X:ℝ) / (2*w))
    (fun z => (commonParam w z)^e * F z)) :
    OnStrips (((X:ℝ)-e) / (2*w)) F := by
  intro R
  obtain ⟨C,A,hA⟩ := h R
  refine ⟨C,A,fun z hz hr => ?_⟩
  have he := hA z hz hr
  rw [norm_mul,norm_pow,norm_common] at he
  apply le_of_mul_le_mul_left _ (show 0 < rate (e/(2*(w:ℝ))) z from Real.exp_pos _)
  apply he.trans_eq
  rw [mul_left_comm,rate,rate,rate,← Real.exp_add]
  congr 2
  ring

def contractRows (σ : K →+* ℂ) (c : I → K) (B : I → ℍ → ℂ) (z : ℍ) :=
  ∑ i, σ (c i) * B i z

theorem cut_decay {σ : K →+* ℂ} {A : I → PowerSeries K} {B : I → ℍ → ℂ}
    (ha : ∀ i, Expands σ (commonParam w) (A i) (fun z => commonParam w z ^ e * B i z))
    {c : I → K} (hc : ∑ i, c i • (table X A).row i = 0) :
    OnStrips (((X:ℝ)-e) / (2*w)) (contractRows σ c B) := by
  let a (n : ℕ) := ∑ i, σ (c i)*σ (coeff n (A i))
  have hz (n : ℕ) (hn : n < X) : a n = 0 := by
    have h := congrArg σ (congrFun hc (⟨n,by omega⟩ : Fin (X+1)))
    simpa only [a,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,table,Matrix.row,
      Matrix.of_apply,cut,map_sum,map_mul,map_zero,Pi.zero_apply] using h
  apply strip_cancel
  apply vanishing_bound hz
  intro z
  have hh := hasSum_sum (s := univ) (fun i _ => (ha i z).mul_left (σ (c i)))
  simp only [contractRows,a,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  simpa only [mul_left_comm (σ _) (commonParam w z ^ e) _] using hh

end Wronskian
end MockCoefficients
