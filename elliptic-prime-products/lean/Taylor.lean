module
public import PrimeSum
@[expose] public section
noncomputable section
namespace PrimeBands.LocalData
open Real Filter

private theorem cubic {x : ℝ} (hx : |x| ≤ 1/2) :
    |log (1-x) + x + x^2/2| ≤ 2*|x|^3 := by
  have h := abs_log_sub_add_sum_range_le (by linarith : |x| < 1) 2
  norm_num [Finset.sum_range_succ] at h
  rw [show log (1-x) + x + x^2/2 = x + x^2/2 + log (1-x) by ring]
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ |x|^3)]

private theorem taylor {p a : ℝ} (hp : 6 ≤ √p) (hp' : 0 < p) (ha : |a| ≤ 2 * √p) :
    |log ((p+1-a)/p) + a/p - (2-a^2/p)/p/2| ≤ 60/(√p)^3 := by
  have hr : 0 < √p := by positivity
  have hs := sq_sqrt hp'.le
  let x := (a-1)/p
  have hx : |x| ≤ 3/√p := by
    unfold x; rw [abs_div,abs_of_pos hp']
    rw [div_le_div_iff₀ hp' hr]
    have hh := abs_sub a 1
    rw [abs_one] at hh
    nlinarith
  have h₁ := cubic (hx.trans (by field_simp; linarith))
  have he : (p+1-a)/p = 1-x := by unfold x; field_simp; ring
  have he' : a/p - (2-a^2/p)/p/2 = x + x^2/2 + (2*a-1)/(2*p^2) := by
    unfold x; field_simp; ring
  rw [he,add_sub_assoc,he',← add_assoc,← add_assoc]
  refine (abs_add_le _ _).trans ((add_le_add h₁ (le_refl _)).trans ?_)
  have hb : |2*a-1| ≤ 5*√p := by
    have hh := abs_sub (2*a) 1
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_one] at hh
    linarith
  rw [abs_div (2*a-1),abs_of_pos (by positivity : 0 < 2*p^2)]
  calc
    _ ≤ 2*(3/√p)^3 + (5*√p)/(2*p^2) := by gcongr
    _ ≤ _ := by field_simp; nlinarith [congrArg (fun x : ℝ => x^2) hs]

theorem product_moment (E : LocalData) (hN : 0 < E.N) :
    LogMoment (fun n => E.coeff n - E.linear n - 1/2*E.second n) := by
  apply higher_powers 1 (s := 3/2) (C := 60) (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [eventually_gt_atTop E.N,eventually_ge_atTop 36] with n hn hp he
  have hpr : n.Prime := by
    by_contra h
    exact he (by simp [coeff,factor,linear,second,quadratic,h])
  refine ⟨⟨n,0,hpr.two_le,by simp⟩,?_⟩
  have hb : ¬ n ∣ E.N := fun h => hn.not_ge (Nat.le_of_dvd hN h)
  have h₁ : (36:ℝ) ≤ n := by exact_mod_cast hp
  have h₂ : (0:ℝ) < n := by linarith
  have h₃ : 6 ≤ √n := (le_sqrt (by norm_num) h₂.le).mpr (by linarith)
  have hh := taylor h₃ h₂ (E.hasse n hpr hb)
  rw [coeff,factor,linear,second,quadratic,ite_eq_left ⟨hpr,hb⟩,ite_eq_left hpr,ite_eq_left ⟨hpr,hb⟩]
  have hpow : (n:ℝ)^(3/2:ℝ) = (√n)^3 := by
    rw [sqrt_eq_rpow,← rpow_mul_natCast h₂.le]; norm_num
  rw [hpow]
  have hi := mul_le_mul_of_nonneg_right hh (log_nonneg (by linarith : (1:ℝ) ≤ n))
  rw [← abs_of_nonneg (log_nonneg (by linarith : (1:ℝ) ≤ n)),← abs_mul] at hi
  convert hi using 1
  · congr 1; ring
  · rw [abs_of_nonneg (log_nonneg (by linarith : (1:ℝ) ≤ n))]; ring

end PrimeBands.LocalData
