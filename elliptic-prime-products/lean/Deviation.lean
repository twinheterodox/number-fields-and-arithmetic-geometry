module
public import Grid
@[expose] public section
noncomputable section
namespace PrimeBands
open Real Filter Set

private theorem linearize {q u L z : ℝ} (hl : 6 ≤ L) (hq : L^2 ≤ q) (hu : |u| ≤ 1)
    (hz : 0 < z) (hb : |q*log z| ≤ 2*L) :
    |(q+u)*(z-1)-q*log z| ≤ 9 := by
  have hp : 0 < q := by nlinarith
  have hu' := abs_le.mp hu
  have hy : 0 < q+u := by nlinarith
  rw [abs_mul,abs_of_pos hp] at hb
  have hm : |log z| ≤ 1 := by
    apply le_of_mul_le_mul_left _ hp
    nlinarith
  have hsq := pow_le_pow_left₀ (by positivity) hb 2
  rw [mul_pow,sq_abs] at hsq
  have hq' : q * log z ^ 2 ≤ 4 := by
    apply le_of_mul_le_mul_left _ hp
    nlinarith
  have he := abs_exp_sub_one_sub_id_le hm
  rw [exp_log hz] at he
  have ha : |(q+u)*(z-1-log z)| ≤ 8 := by
    rw [abs_mul,abs_of_pos hy]
    nlinarith [mul_le_mul he (show q+u ≤ 2*q by nlinarith) hy.le (sq_nonneg (log z))]
  have hb' : |u*log z| ≤ 1 := by
    rw [abs_mul]; nlinarith [abs_nonneg u]
  rw [show (q+u)*(z-1)-q*log z = (q+u)*(z-1-log z)+u*log z by ring]
  exact (abs_add_le _ _).trans (by linarith)

theorem peak_cross (F : Inputs) {η : ℝ} (he : 0 < η) (he' : η ≤ 1/4) :
    ∀ᶠ L : ℝ in atTop, ∀ q : ℕ, 2*exp (exp L/2) ≤ q → (q:ℝ)+1 ≤ exp (exp L) →
    ∀ t ∈ Ioc (offset L) (2*offset L), ∀ s : Bool,
      |observed F.curve.toData q s t - (log (1/t) - F.curve.constant)| ≤ 1 + 2*offset L →
      Cross F.R s (exp (q + orient s t)) η := by
  let B := |shift F.E| + 2*F.rank + 14
  filter_upwards [heights (C:=1) le_rfl,log_grows 6 B (show 0 < η/2 by positivity),
    grows 1 2 one_pos,tendsto_exp_atTop.eventually (grows 1 1 (show (0:ℝ)<1/2 by norm_num))]
    with L h hsmall hsq hbig q hq hq' t ht s hobs
  obtain ⟨hl,_,_,_,_,hh,hsmall'⟩ := h
  rw [one_mul,one_mul] at hsq
  rw [one_mul,pow_one,one_div,inv_mul_eq_div] at hbig
  have hl' : 0 < L := by linarith
  have hp : (0:ℝ) < q := by linarith [exp_pos (exp L/2)]
  have ht' : 0 < t := hh.trans ht.1
  have hu : |orient s t| ≤ 1 := by
    cases s <;> simp [orient,abs_of_pos ht'] <;> linarith [ht.2]
  have hu' := abs_le.mp hu
  let y := (q:ℝ)+orient s t
  have hy' : exp (exp L/2) ≤ y := by
    unfold y
    linarith [one_le_exp_iff.mpr (show 0 ≤ exp L/2 by positivity)]
  have hy : 0 < y := (exp_pos _).trans_le hy'
  have hly : L-1 ≤ log (log y) ∧ log (log y) ≤ L := by
    have hlb := log_le_log (exp_pos _) hy'
    have hub := log_le_log hy (show y ≤ exp (exp L) by unfold y; linarith)
    rw [log_exp] at hlb hub
    have hlo := log_le_log (by positivity) hlb
    have hhi := log_le_log (by linarith [exp_pos L]) hub
    rw [log_div (exp_pos _).ne' (by norm_num),log_exp] at hlo
    rw [log_exp] at hhi
    exact ⟨by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)], hhi⟩
  have hlt : L-6*log L-1 ≤ log (1/t) ∧ log (1/t) ≤ L := by
    have hlo := log_le_log ht' ht.2
    have hhi := log_le_log hh ht.1.le
    rw [log_mul (by norm_num) hh.ne'] at hlo
    rw [offset,log_div (by positivity) (exp_pos _).ne',log_pow,log_exp] at hlo hhi
    rw [one_div,log_inv]
    push_cast at hlo hhi
    constructor <;> linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
      log_nonneg (show 1 ≤ L by linarith)]
  let a := (q:ℝ)*log (F.R (exp y))
  let d := (q:ℝ)*log (y/q)
  have hd : |d| ≤ 2 := by
    have h₁ : |d-orient s t| ≤ 1 := (log_center_bias hp hy).trans
      ((div_le_iff₀ hy).mpr (by nlinarith [one_le_exp_iff.mpr (show 0 ≤ exp L/2 by positivity)]))
    exact abs_le.mpr (by constructor <;> linarith [abs_le.mp h₁])
  have htr : observed F.curve.toData q s t = orient s (a+F.rank*d) := by
    change orient s (translated F.E.product F.C F.rank q (orient s t)) = _
    rw [translate_eq (F.E.product_pos _) (show 0 < F.C from F.pos) hp hy]
    congr 1
    change (q:ℝ)/y * (y * log (F.R (exp y))) + _ = _
    unfold a d
    field_simp
    rfl
  rw [htr] at hobs
  change |orient s (a+F.rank*d) - (log (1/t) - shift F.E)| ≤ _ at hobs
  have hd' : |(F.rank:ℝ)*d| ≤ 2*F.rank := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    nlinarith [Nat.cast_nonneg (α:=ℝ) F.rank]
  have ha : |orient s a-log (log y)| + 9 ≤ η * log (log y) := by
    have hm : 6*log L+B ≤ η * log (log y) := by nlinarith [hly.1]
    unfold B at hm
    rw [← le_sub_iff_add_le,abs_le]
    cases s <;> simp only [orient,ite_true,Bool.false_eq_true,ite_false] at hobs ⊢ <;>
      constructor <;> linarith [abs_le.mp hobs,abs_le.mp hd',le_abs_self (shift F.E),
        neg_le_abs (shift F.E),log_nonneg (show 1 ≤ L by linarith)]
  have hb : |a| ≤ 2*L := by
    have hle : η * log (log y) ≤ 1/4*L := mul_le_mul he' hly.2 (by linarith) (by norm_num)
    rw [abs_le]
    have hu'' := abs_le.mp (show |orient s a-log (log y)| ≤ 1/4*L by linarith)
    cases s <;> simp [orient] at hu'' <;> constructor <;> linarith
  have hz : 0 < F.R (exp y) := by
    unfold Inputs.R ratio
    rw [log_exp]
    exact div_pos (F.E.product_pos _) (mul_pos F.pos (by positivity))
  have hh' : |y*(F.R (exp y)-1)-a| ≤ 9 := linearize hl (by linarith : L^2 ≤ (q:ℝ)) hu hz hb
  have hfinal : |orient s (F.R (exp y)-1)*y - log (log y)| ≤ η * log (log y) := by
    have hr := abs_le.mp (show |orient s a-log (log y)| ≤ η*log (log y)-9 by linarith)
    rw [abs_le]
    cases s <;> simp [orient] at hr ⊢ <;> constructor <;> linarith [abs_le.mp hh']
  change Cross F.R s (exp y) η
  rw [Cross,log_exp]
  refine ⟨by linarith,?_,hfinal⟩
  apply pos_of_mul_pos_left _ hy.le
  nlinarith [(abs_le.mp hfinal).1,hly.1]

end PrimeBands
