module
public import Arithmetic
@[expose] public section
noncomputable section
namespace PrimeBands
open Real MeasureTheory Filter Set

theorem logSum_sub (f g : ℕ → ℝ) (t : ℝ) :
    logSum (fun n => f n - g n) t = logSum f t - logSum g t := by
  simp only [logSum,steps,Finset.sum_sub_distrib]

theorem logSum_mul (f : ℕ → ℝ) (C t : ℝ) :
    logSum (fun n => C * f n) t = C * logSum f t := by
  simp only [logSum,steps,Finset.mul_sum]

namespace LocalData
variable {E : LocalData} {d Λ : ℕ → ℝ}

theorem Rankin.moment (he : 0 < E.N) (h : E.Rankin d) (hΛ : ClassicalCoeff Λ) :
    LogMoment (fun n => (2*Λ n - d n)/n - E.second n) := by
  apply higher_powers 2 (s := 1) (C := 6) (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [eventually_gt_atTop E.N,eventually_ge_atTop 2] with n hn hn' hne
  have hnp : ¬ n.Prime := by
    intro hp
    have hb : ¬ n ∣ E.N := fun h => hn.not_ge (Nat.le_of_dvd he h)
    apply hne
    rw [second,quadratic,ite_eq_left ⟨hp,hb⟩,h.prime n hp hb,hΛ.prime n hp]
    ring
  have hs : E.second n = 0 := by simp [second,quadratic,hnp]
  simp only [hs,sub_zero,rpow_one] at hne ⊢
  have hx : ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ n = p^k := by
    by_cases h0 : Λ n = 0
    · exact h.support n hn' fun hn => hne (by simp [hn,h0])
    exact hΛ.support n hn' h0
  obtain ⟨p,k,hp,hk,hpk⟩ := hx
  have hk' : 2 ≤ k := by
    by_contra! hk'
    have : k = 1 := by omega
    exact hnp (by simpa [hpk,this] using hp)
  refine ⟨⟨p,k-2,hp.two_le,by rwa [Nat.add_sub_of_le hk']⟩,?_⟩
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [hΛ.size n hn',h.size n hn']

theorem PNT.combine (hl : PNT Λ) (hd : PNT d) : PNT (fun n => 2*Λ n - d n) := by
  obtain ⟨K,hk,h⟩ := hl
  obtain ⟨L,hl,h'⟩ := hd
  refine ⟨2*K+L,by positivity,fun t ht => ?_⟩
  rw [logSum_sub,logSum_mul,show 2*logSum Λ t - logSum d t - exp t =
    2*(logSum Λ t-exp t)-(logSum d t-exp t) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  refine (add_le_add (mul_le_mul_of_nonneg_left (h t ht) (by norm_num : (0:ℝ)≤2))
    (h' t ht)).trans (le_of_eq ?_)
  ring

theorem PNT.reciprocals (h : PNT d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a b : ℝ, 1 ≤ a → a ≤ b →
      |logSum (fun n => d n/n) b - logSum (fun n => d n/n) a - (b-a)| ≤ K/a := by
  obtain ⟨K,hk,h⟩ := h
  refine ⟨3*K,by positivity,fun a b ha hab => ?_⟩
  have hap : 0 < a := by linarith
  let F := fun t => logSum d t * exp (-t)
  have hf (t : ℝ) (ht : 1 ≤ t) : |F t - 1| ≤ K*(1/t^2) := by
    unfold F
    rw [exp_neg,← div_eq_mul_inv,div_sub_one (exp_pos _).ne',abs_div,abs_of_pos (exp_pos _)]
    refine (div_le_div_of_nonneg_right (h t ht) (exp_pos t).le).trans (le_of_eq ?_)
    field_simp
  have hu (t : ℝ) (ht : a ≤ t) : |F t - 1| ≤ K/a := by
    refine (hf _ (ha.trans ht)).trans ?_
    rw [← mul_div_assoc,mul_one]
    gcongr; nlinarith
  have hi : IntervalIntegrable F volume a b :=
    (partial_int d hab).mul_continuousOn (by fun_prop)
  have he (x : ℝ) : logSum (fun n : ℕ => d n * exp (-log n)) x = logSum (fun n => d n/n) x := by
    refine Finset.sum_congr (s₁ := Finset.Icc 2 ⌊exp x⌋₊) rfl fun n hn => ?_
    have hn' : 0 < n := lt_of_lt_of_le (by decide) (Finset.mem_Icc.mp hn).1
    simp only [exp_neg,exp_log (by positivity : (0:ℝ)<n),div_eq_mul_inv]
  have hm := partial_summation d hab (f := fun t => exp (-t)) (g := fun t => exp (-t))
    (fun x _ => by simpa using (hasDerivAt_id' x).neg.exp) (by fun_prop)
  rw [he,he] at hm
  have hb := kernel_bound hap hab hk (hi.sub intervalIntegrable_const) (fun t ht => hf _ (ha.trans ht.1))
  rw [intervalIntegral.integral_sub hi intervalIntegrable_const,intervalIntegral.integral_const,
    smul_eq_mul,mul_one] at hb
  rw [hm]
  change |F b - F a + (∫ t in a..b, F t) - (b-a)| ≤ _
  rw [show 3*K/a = K/a + K/a + K/a by ring,abs_le]
  constructor <;> linarith [abs_le.mp (hu a le_rfl),abs_le.mp (hu b hab),abs_le.mp hb]

end LocalData
end PrimeBands
