module

public import Mathlib

@[expose] public section
noncomputable section
namespace OnoSums

open Real Finset
def z (j : ℕ) := 1 / ((j:ℝ) * √(j:ℝ))

theorem z_nn (j : ℕ) : 0 ≤ z j := by unfold z; positivity

theorem z_step (x : ℝ) (hx : 0 < x) :
    1 / ((x+1)*√(x+1)) + 2/√(x+1) ≤ 2/√x := by
  have hx' : 0 < x+1 := by linarith
  have h : √x ≤ 2*(x+1)*(√(x+1) - √x) := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < √(x+1)+√x)
    have hl := Real.sqrt_le_sqrt (show x ≤ x+1 by linarith)
    calc
      _ ≤ √(x+1)*(√(x+1)+√(x+1)) :=
        mul_le_mul hl (add_le_add le_rfl hl) (by positivity) (by positivity)
      _ = _ := by
        rw [mul_assoc (2*(x+1)),mul_comm (√(x+1) - √x),← sq_sub_sq,
          Real.sq_sqrt hx'.le,Real.sq_sqrt hx.le]
        nlinarith [Real.sq_sqrt hx'.le]
  field_simp
  linarith

theorem z_partial (n : ℕ) :
    (∑ j ∈ range (n+2), z j) + 2/√((n:ℝ)+1) ≤ 3 := by
  induction n with
  | zero => norm_num [z,Finset.sum_range_succ]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hh := z_step ((n:ℝ)+1) (by positivity)
    unfold z at *
    push_cast
    rw [show (n:ℝ)+2 = (n:ℝ)+1+1 by ring]
    linarith

theorem z_sum : Summable z ∧ (∑' j, z j) ≤ 3 := by
  have bound (n : ℕ) : (∑ j ∈ range n, z j) ≤ 3 := by
    apply le_trans _ ((le_add_of_nonneg_right (by positivity)).trans (z_partial n))
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (by omega)) (fun i _ _ => z_nn i)
  exact ⟨summable_of_sum_range_le z_nn bound,Real.tsum_le_of_sum_range_le z_nn bound⟩

end OnoSums
