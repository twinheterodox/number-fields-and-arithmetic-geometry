module

public import MockCoefficients.WronskianCauchy
public import MockCoefficients.CommonParam

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Wronskian
open Finset Function
open scoped Classical

open Arcs Jet UpperHalfPlane Monodromy Minors
variable {w N : ℕ} {a : ℕ → ℂ} {F : ℍ → ℂ}

theorem vanish_series {u v : ℂ} (hv : 0 < ‖v‖) (hu : ‖u‖ ≤ ‖v‖)
    (ha : ∀ n < N, a n = 0) (n : ℕ) :
    ‖a n * u^n‖ ≤ ‖a n * v^n‖ * (‖u‖/‖v‖)^N := by
  by_cases hn : n < N
  · simp [ha n hn]
  rw [norm_mul,norm_mul,norm_pow,norm_pow]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (div_nonneg (norm_nonneg u) hv.le)
      ((div_le_one hv).mpr hu) (le_of_not_gt hn)) (by positivity))
  rw [mul_assoc,div_pow,mul_div_cancel₀ _ (pow_ne_zero _ hv.ne')]

theorem norm_common (w n : ℕ) (z : ℍ) :
    ‖commonParam w z‖^n = rate (n/(2*(w:ℝ))) z := by
  rw [commonParam,Periodic.norm_qParam,← Real.exp_nat_mul,rate]
  change Real.exp ((n:ℝ) * (-2 * Real.pi * z.im / (2*w))) = _
  congr 1
  ring

theorem vanishing_bound (ha : ∀ n < N, a n = 0)
    (hf : ∀ z, HasSum (fun n => a n * commonParam w z ^ n) (F z)) :
    OnStrips (N / (2*(w:ℝ))) F := by
  intro R
  let v : ℍ := ⟨Complex.I,by simp⟩
  let t := commonParam w
  let b (n : ℕ) := ‖a n * t v ^ n‖
  have hs : Summable b := (hf v).summable.norm
  have hv : 0 < ‖t v‖ := norm_pos_iff.mpr (Periodic.qParam_ne_zero _)
  refine ⟨(∑' n, b n) / ‖t v‖^N,v.im,fun z hz _ => ?_⟩
  have hu : ‖t z‖ ≤ ‖t v‖ := by
    simp only [t,commonParam,Periodic.norm_qParam,Real.exp_le_exp]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonpos_left hz (by have := Real.pi_pos; linarith)
  have he := (hf z).summable.norm.tsum_le_tsum (vanish_series hv hu ha)
    (hs.mul_right ((‖t z‖/‖t v‖)^N))
  rw [tsum_mul_right,div_pow] at he
  rw [← norm_common,← (hf z).tsum_eq]
  apply (norm_tsum_le_tsum_norm (hf z).summable.norm).trans
  apply he.trans_eq
  dsimp [t]
  ring

end Wronskian
end MockCoefficients
