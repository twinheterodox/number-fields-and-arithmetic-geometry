module

public import MockCoefficients.WronskianMatrix

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Wronskian
open Finset Function
open scoped Classical

open Matrix Filter
open scoped Topology
variable {n : ℕ} {z : ℂ} {f g : Fin n → ℂ → ℂ}

theorem local_deriv {F G : ℂ → ℂ} (h : F =ᶠ[𝓝 z] G) (k : ℕ) :
    iteratedDeriv k F =ᶠ[𝓝 z] iteratedDeriv k G := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [iteratedDeriv_succ,iteratedDeriv_succ]
    exact ih.deriv

theorem local_det (h : ∀ i, f i =ᶠ[𝓝 z] g i) :
    determinant f z = determinant g z := by
  unfold determinant
  congr 1
  ext i j
  exact (local_deriv (h j) i.val).eq_of_nhds

def normalize (f : Fin (n+1) → ℂ → ℂ) (i : Fin n) (z : ℂ) := f i.succ z / f 0 z

def normalized (f : Fin (n+1) → ℂ → ℂ) : Fin (n+1) → ℂ → ℂ :=
  Fin.cons (fun _ => 1) (normalize f)

def reduce (f : Fin (n+1) → ℂ → ℂ) (i : Fin n) := deriv (normalize f i)

theorem normalized_det (f : Fin (n+1) → ℂ → ℂ) (z : ℂ) :
    determinant (normalized f) z = determinant (reduce f) z := by
  rw [determinant,det_succ_column_zero,Finset.sum_eq_single 0]
  · have he : (jets (normalized f) z).submatrix (Fin.succAbove 0) Fin.succ =
        jets (reduce f) z := by
      ext i j
      simp [jets,normalized,reduce,iteratedDeriv_succ']
    rw [he]
    simp [jets,normalized,determinant]
  · intro i _ hi
    cases i using Fin.cases with
    | zero => exact (hi rfl).elim
    | succ i => simp [jets,normalized,iteratedDeriv_succ']
  · simp

theorem normalize_analytic {F : Fin (n+1) → ℂ → ℂ}
    (hf : ∀ i, AnalyticAt ℂ (F i) z) (hz : F 0 z ≠ 0) (i : Fin n) :
    AnalyticAt ℂ (normalize F i) z :=
  (hf i.succ).div (hf 0) hz

theorem reduce_det {F : Fin (n+1) → ℂ → ℂ}
    (hf : ∀ i, AnalyticAt ℂ (F i) z) (hz : F 0 z ≠ 0) :
    determinant F z = F 0 z ^ (n+1) * determinant (reduce F) z := by
  have hg (i) : AnalyticAt ℂ (normalized F i) (id z) := by
    cases i using Fin.cases with
    | zero => simp only [normalized,Fin.cons_zero]; exact analyticAt_const
    | succ i => simpa [normalized] using normalize_analytic hf hz i
  have he (i) : F i =ᶠ[𝓝 z] transformed (F 0) id (normalized F i) := by
    filter_upwards [(hf 0).continuousAt.eventually_ne hz] with x hx
    cases i using Fin.cases <;> simp [transformed,normalized,normalize]
    rw [mul_comm,div_mul_cancel₀ _ hx]
  rw [local_det he,transform (hf 0) analyticAt_id hg,normalized_det]
  simp

end Wronskian
end MockCoefficients
