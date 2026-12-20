module
public import Comparison
@[expose] public section
noncomputable section
namespace PrimeBands
open MeasureTheory Real Set

namespace Ordinates

variable {γ : ℕ → ℝ} (O : Ordinates γ)

private theorem kernel_lower {w T H : ℝ} (hw : 0 < w) (ht : w ≤ T) (hh : 0 < H) :
    π-2/H ≤ ∫ t in -H..T+H, weight (t-w) := by
  have hc : Continuous (fun x => weight (x-w)) :=
    continuous_const.div (by fun_prop) (fun x => by positivity)
  have hd (t : ℝ) : HasDerivAt (fun x => arctan (x-w)) (weight (t-w)) t := by
    simpa [weight, Function.comp_def,one_div] using
      ((hasDerivAt_arctan' (t-w)).comp t ((hasDerivAt_id' t).sub_const w))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hc.intervalIntegrable _ _)]
  have hu := arctan_le_arctan_iff.mpr (show H ≤ T+H-w by linarith)
  have hl := arctan_le_arctan_iff.mpr (show -H-w ≤ -H by linarith)
  rw [arctan_neg] at hl
  have hh' := arctan_le_self (inv_nonneg.mpr hh.le)
  rw [arctan_inv_of_pos hh] at hh'
  rw [show 2/H = 2*H⁻¹ by ring]
  linarith

private theorem bookkeep {x C : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ C) :
    (exp x + 2*(x+2))*(x+C) ≤ (x/π + (30+8*C)) * exp x * (π-2/(x+2)) := by
  have hp := pi_gt_three
  have hh : 0 < x+2 := by linarith
  have h₁ : x+2 ≤ 2*exp x := by linarith [add_one_le_exp x]
  have h₂ : x^2 ≤ 4*exp x := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ x/2) ((le_add_of_nonneg_right zero_le_one).trans
      (add_one_le_exp (x/2))) 2
    rw [sq (exp _),← exp_add,add_halves] at h
    linarith
  have h₃ : 2/(x+2) ≤ 1 := by field_simp; linarith
  have h₄ : 2/(x+2) * (x/π) ≤ 1 := by field_simp; nlinarith
  have h₅ : x + 20 + 5*C ≤ (x/π + (30+8*C)) * (π-2/(x+2)) := by
    rw [add_mul,mul_sub,div_mul_cancel₀ _ pi_pos.ne']
    nlinarith [mul_le_mul_of_nonneg_left h₃ hc,mul_le_mul_of_nonneg_left hp.le hc]
  rw [mul_right_comm _ (exp x)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h₅ (exp_pos _).le)
  nlinarith [mul_le_mul_of_nonneg_left h₁ hc, add_one_le_exp x]

/-- Integrate on a padded interval. The padding is only log T + 2, enough
to retain the coefficient 1/π while absorbing the boundary cost in O(T). -/
theorem count (x : ℝ) (hx : 0 ≤ x) :
    ((O.J x).card:ℝ) ≤ (x/π+(30+8*(log 5+O.C)))*exp x := by
  let H := x+2
  have hh : 0 < H := by unfold H; linarith
  have hl : -H ≤ exp x + H := by linarith [exp_pos x]
  have h₁ : H ≤ 2*exp x := by unfold H; linarith [add_one_le_exp x]
  have h₀ : 0 < π-2/H := by
    rw [sub_pos,div_lt_iff₀ hh]
    unfold H
    nlinarith [pi_gt_three]
  have hc (i : ℕ) (_ : i ∈ O.J x) :
      IntervalIntegrable (fun t => weight (t-γ i)) volume (-H) (exp x + H) :=
    (show Continuous (fun t => weight (t-γ i)) from
      continuous_const.div (by fun_prop) (fun t => by positivity)).intervalIntegrable _ _
  apply le_of_mul_le_mul_right _ h₀
  calc
    _ = ∑ _i ∈ O.J x, (π-2/H) := by simp [mul_sub]
    _ ≤ ∑ i ∈ O.J x, ∫ t in -H..exp x+H, weight (t-γ i) :=
      Finset.sum_le_sum fun i hi => kernel_lower (O.pos i) ((O.mem i x).mp hi) hh
    _ = ∫ t in -H..exp x+H, ∑ i ∈ O.J x, weight (t-γ i) :=
      (intervalIntegral.integral_finsetSum hc).symm
    _ ≤ ∫ _t in -H..exp x+H, x+(log 5+O.C) := by
      have hi := IntervalIntegrable.sum _ hc
      rw [show (∑ i ∈ O.J x, fun t => weight (t-γ i)) = (fun t => ∑ i ∈ O.J x, weight (t-γ i)) by ext; simp only [Finset.sum_apply]] at hi
      apply intervalIntegral.integral_mono_on hl hi intervalIntegrable_const
      intro t ht
      have ht' : |t| ≤ exp x + H := abs_le.mpr ⟨by linarith [ht.1,exp_pos x],ht.2⟩
      have h₂ := log_le_log (by positivity : 0 < 2+|t|)
        (show 2+|t| ≤ 5*exp x by linarith [one_le_exp hx])
      rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at h₂
      linarith [O.poisson (O.J x) t]
    _ ≤ _ := by
      rw [intervalIntegral.integral_const,smul_eq_mul,show exp x+H- -H = exp x+2*(x+2) by unfold H; ring]
      exact bookkeep hx (add_nonneg (log_nonneg (by norm_num)) O.nonneg)

def counts : Counts γ where
  pos := O.pos
  J := O.J
  mem := O.mem
  B := 30+8*(log 5+O.C)
  W := 1+log 3+O.C
  bpos := by have := O.nonneg; positivity
  wpos := by have := O.nonneg; positivity
  count := O.count
  localCount i s := by
    refine (O.poisson s _).trans ?_
    have hi := O.pos i
    rw [abs_of_pos hi]
    let m := max 1 (log (γ i))
    have hm : 1 ≤ m := le_max_left ..
    have hu : γ i ≤ exp m := (log_le_iff_le_exp hi).mp (le_max_right ..)
    have he := log_le_log (by positivity : 0 < 2+γ i)
      (show 2+γ i ≤ 3*exp m by linarith [one_le_exp (show 0 ≤ m by linarith)])
    rw [log_mul (by norm_num) (exp_pos _).ne',log_exp] at he
    change _ ≤ _ * m
    nlinarith [log_nonneg (by norm_num : (1:ℝ) ≤ 3),O.nonneg]

end Ordinates
end PrimeBands
