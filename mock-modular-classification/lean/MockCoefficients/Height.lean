module

public import MockCoefficients.Partition

@[expose] public section
noncomputable section
namespace MockCoefficients
open Finset Function


namespace Arcs
open Filter Complex Set
open scoped Topology

def height (b : ℝ) (n : ℕ) := Real.sqrt (Real.sqrt (b / (2 * Real.pi) / n))

theorem height_pos {b : ℝ} (hb : 0 < b) {n : ℕ} (hn : 0 < n) : 0 < height b n := by
  unfold height
  positivity

theorem height_limit (b : ℝ) : Tendsto (height b) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => b / (2 * Real.pi) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  unfold height
  simpa only [Real.sqrt_zero] using ht.sqrt.sqrt

theorem height_eq {b : ℝ} (hb : 0 < b) {n : ℕ} (hn : 0 < n) :
    2 * Real.pi * n * height b n ^ 4 = b := by
  unfold height
  rw [show 4 = 2*2 by rfl,pow_mul,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  field_simp

theorem root_period {x : ℝ} {q : ℕ} {m : ℤ} (h : (q:ℝ)*x = m) : root x ^ q = 1 := by
  rw [root,← Complex.exp_nat_mul,Complex.exp_eq_one_iff]
  refine ⟨-m,?_⟩
  rw [Int.cast_neg,← ofReal_intCast,← h,ofReal_mul,ofReal_natCast]
  unfold freqArg
  push_cast
  ring

theorem root_distinct {l x y : ℝ} (hx : x ∈ Ioo l (l+1)) (hy : y ∈ Ioo l (l+1))
    (h : root x = root y) : x = y := by
  obtain ⟨m,hm⟩ := exp_eq_exp_iff_exists_int.mp h
  have ht : y - x = (m:ℝ) := by
    apply ofReal_inj.mp
    apply mul_right_cancel₀ (show (2:ℂ) * Real.pi * I ≠ 0 from
      mul_ne_zero (by exact_mod_cast (show (2:ℝ) * Real.pi ≠ 0 by positivity)) I_ne_zero)
    rw [ofReal_intCast, eq_sub_iff_add_eq'.mpr hm.symm,ofReal_sub]
    simp only [freqArg,Nat.cast_one]
    ring
  obtain ⟨h₁,h₂⟩ := hx
  obtain ⟨h₃,h₄⟩ := hy
  have hu : -1 < m := by exact_mod_cast (show (-1:ℝ) < m by linarith)
  have hv : m < 1 := by exact_mod_cast (show (m:ℝ) < 1 by linarith)
  rw [show m = 0 by omega,Int.cast_zero] at ht
  exact (sub_eq_zero.mp ht).symm

end Arcs

end MockCoefficients
