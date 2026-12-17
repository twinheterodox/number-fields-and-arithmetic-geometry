module

public import MockCoefficients.Characters

@[expose] public section
noncomputable section
namespace MockCoefficients
open Finset Function


namespace Projection
open Complex
open scoped Classical ComplexConjugate

variable {q : ℕ} {w : ℝ}

def shift (w : ℝ) (q j : ℕ) : ℝ := w * j / q

theorem moved (hw : 0 < w) (q j : ℕ) (z : ℂ) :
    Periodic.qParam w (z + ↑(shift w q j)) =
      Periodic.qParam w z * root q ^ j := by
  rw [Periodic.qParam,Periodic.qParam,root,← Complex.exp_nat_mul,← Complex.exp_add]
  congr 1
  unfold shift
  push_cast
  by_cases h : q = 0
  · simp [h]
  · have hw₀ : (w:ℂ) ≠ 0 := ofReal_ne_zero.mpr hw.ne'
    field_simp [hw₀]


theorem phase_conj (q r j : ℕ) : conj (phase q r j) = (phase q r j)⁻¹ := by
  rw [phase,map_pow,root,← Complex.exp_conj,← inv_pow,← Complex.exp_neg]
  simp [map_ofNat,neg_div]

theorem average_move (hw : 0 < w) (hq : 0 < q) (r n : ℕ) (z a : ℂ) :
    average q r (fun j => a * Periodic.qParam w (z + ↑(shift w q j)) ^ n) =
      if n ≡ r [MOD q] then a * Periodic.qParam w z ^ n else 0 := by
  rw [← coefficient hq]
  congr 1
  funext j
  rw [moved hw,mul_pow,phase,mul_comm n,pow_mul]
  ring

theorem sum_average {α : Type} {x : ℕ → α → ℂ} {y : ℕ → ℂ} {r : ℕ}
    (h : ∀ j ∈ range q, HasSum (x j) (y j)) :
    HasSum (fun i => average q r (fun j => x j i)) (average q r y) :=
  (hasSum_sum (fun j hj => (h j hj).mul_left (phase q r j)⁻¹)).mul_left _

def project (w : ℝ) (q r : ℕ) (F : ℂ → ℂ) (z : ℂ) :=
  average q r (fun j => F (z + ↑(shift w q j)))

theorem project_series (hw : 0 < w) (hq : 0 < q) (r : ℕ) {F : ℂ → ℂ} {a : ℕ → ℂ}
    (ha : ∀ z : ℂ, 0 < z.im → HasSum (fun n => a n * Periodic.qParam w z ^ n) (F z))
    {z : ℂ} (hz : 0 < z.im) :
    HasSum (fun n => if n ≡ r [MOD q] then a n * Periodic.qParam w z ^ n else 0)
      (project w q r F z) := by
  have ht := sum_average (q := q) (r := r) (fun j _ =>
    ha (z + ↑(shift w q j)) (by simpa using hz))
  simp_rw [average_move hw hq] at ht
  exact ht

end Projection

end MockCoefficients
