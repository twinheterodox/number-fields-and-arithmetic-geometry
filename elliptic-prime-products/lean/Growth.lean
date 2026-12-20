module
public import Inputs

@[expose] public section
noncomputable section
namespace PrimeBands
open Real Filter Set
open scoped Topology

theorem grows (a : ℝ) (k : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, a*x^k ≤ exp (c*x) := by
  have t := (tendsto_pow_mul_exp_neg_atTop_nhds_zero k).const_mul (a/c^k)
  rw [mul_zero] at t
  filter_upwards [(tendsto_id.const_mul_atTop hc).eventually
    (t.eventually (gt_mem_nhds zero_lt_one))] with x hx
  change a / c^k * ((c*x)^k * exp (-(c*x))) < 1 at hx
  rw [exp_neg,mul_pow,← mul_assoc] at hx
  have he : a / c^k * (c^k*x^k) = a*x^k := by field_simp
  rw [he, ← div_eq_mul_inv, div_lt_iff₀ (exp_pos _),one_mul] at hx
  exact hx.le

theorem log_grows (a b : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, a*log x+b ≤ c*x := by
  filter_upwards [eventually_gt_atTop 0,tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    tendsto_log_atTop.eventually (grows ((a+|b|)/c) 1 one_pos)] with x hx hl he
  rw [pow_one,one_mul,exp_log hx,div_mul_eq_mul_div,(div_le_iff₀ hc)] at he
  nlinarith [le_abs_self b,abs_nonneg b]

def height (C L : ℝ) := exp L / (C*L)
def offset (L : ℝ) := L^6 / exp L

theorem heights {C : ℝ} (hc : 1 ≤ C) :
    ∀ᶠ L : ℝ in atTop, 6 ≤ L ∧ 0 < height C L ∧ height C L ≤ exp L ∧
      L/2 ≤ log (height C L) ∧ log (height C L) ≤ L ∧
      0 < offset L ∧ 2*offset L ≤ 1/4 := by
  filter_upwards [eventually_ge_atTop 6,grows C 1 (show (0:ℝ)<1/2 by norm_num),
    grows 8 6 one_pos] with L hl h g
  rw [one_mul] at g
  have hc' : 0 < C := by linarith
  have hl' : 0 < L := by linarith
  have ht : height C L ≤ exp L := div_le_self (exp_pos _).le (by nlinarith)
  refine ⟨hl, by unfold height; positivity, ht, ?_, ?_, by unfold offset; positivity, ?_⟩
  · rw [height,log_div (exp_pos _).ne' (by positivity),log_exp]
    rw [pow_one] at h
    linarith [log_le_log (by positivity) h,log_exp (1/2*L)]
  · exact (log_le_log (by unfold height; positivity) ht).trans_eq (log_exp _)
  · rw [offset,← mul_div_assoc,div_le_iff₀ (exp_pos _)]
    linarith

end PrimeBands
