module
public import Shape
@[expose] public section
noncomputable section
namespace PrimeBands
open Real MeasureTheory Filter Set

/-- A finite absolute first logarithmic moment makes a tail O(1/y)
at the cutoff exp y. -/
def LogMoment (c : ℕ → ℝ) : Prop := Summable fun n : ℕ => log n * c n

theorem log_weight {x s C : ℝ} (hx : 1 ≤ x) (hc : 0 ≤ C) :
    log x * (C * log x / x ^ s) ≤ (256*C) * x ^ (1/8 - s) := by
  have h := log_le_rpow_div (zero_le_one.trans hx) (by norm_num : (0:ℝ) < 1/16)
  have h' := pow_le_pow_left₀ (log_nonneg hx) h 2
  rw [div_pow,← rpow_mul_natCast (by linarith),show (1/16:ℝ)*(↑(2:ℕ):ℝ) = 1/8 by norm_num] at h'
  rw [rpow_sub (by linarith)]
  field_simp
  have hh : log x ^ 2 ≤ 256 * x ^ (1/8:ℝ) := by convert h' using 1; ring
  nlinarith [mul_le_mul_of_nonneg_left hh hc]

/-- Sum over every base and exponent. No counting theorem for primes
is needed for this estimate. -/
theorem higher_powers {f : ℕ → ℝ} (a : ℕ) {s C : ℝ} (hs : 1/8 < s)
    (ha : 1 < (a:ℝ)*(s - 1/8)) (hc : 0 ≤ C)
    (h : ∀ᶠ n : ℕ in atTop, f n ≠ 0 →
      (∃ p k : ℕ, 2 ≤ p ∧ n = p^(a+k)) ∧ |f n| ≤ C*log n / (n:ℝ)^s) :
    LogMoment f := by
  classical
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  let S := {n : ℕ | N ≤ n ∧ 2 ≤ n ∧ f n ≠ 0}
  have hx (n : S) := (hN n n.property.1 n.property.2.2).1
  choose p k hp hn using hx
  let g := fun n : S => (p n,k n)
  have hi : Function.Injective g := by
    intro x y he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    exact Subtype.ext ((hn x).trans (by rw [h₁,h₂,←hn y]))
  let z := (1/8:ℝ)-s
  have hz : z < 0 := sub_neg.mpr hs
  have hm : Summable fun n : ℕ => (n:ℝ)^((a:ℝ)*z) :=
    summable_nat_rpow.mpr (by unfold z; linarith)
  have hm' := summable_geometric_of_lt_one (show 0 ≤ (2:ℝ)^z by positivity)
    (rpow_lt_one_of_one_lt_of_neg (by norm_num) hz)
  have hsum := ((hm.mul_of_nonneg hm' (fun _ => by simp; positivity)
    (fun _ => by simp; positivity)).mul_left (256*C)).comp_injective hi
  let W := fun n : ℕ => log n * f n
  have hsub : Summable (W ∘ (Subtype.val : S → ℕ)) := by
    refine Summable.of_norm_bounded hsum fun n => ?_
    have hn' : (1:ℝ) ≤ (n.val:ℝ) := by exact_mod_cast le_trans (by decide) n.property.2.1
    have hp' : (2:ℝ) ≤ (p n:ℝ) := by exact_mod_cast hp n
    simp only [Function.comp_apply,W,g,norm_eq_abs,abs_mul,abs_of_nonneg (log_nonneg hn')]
    refine (mul_le_mul_of_nonneg_left (hN _ n.property.1 n.property.2.2).2
      (log_nonneg hn')).trans ((log_weight hn' hc).trans ?_)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    change (n.val:ℝ)^z ≤ _
    rw [hn n,Nat.cast_pow,← rpow_natCast_mul (by positivity), Nat.cast_add,add_mul,
      rpow_add (by linarith : (0:ℝ)<p n),mul_comm (↑(k n):ℝ),rpow_mul_natCast (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (rpow_le_rpow_of_nonpos (by norm_num) hp' hz.le) _) (by positivity)
  have hS : Summable (S.indicator W) := summable_subtype_iff_indicator.mp hsub
  apply hS.congr_atTop
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 2] with n hn₁ hn₂
  by_cases hfn : f n = 0
  · simp [indicator,W,hfn]
  exact indicator_of_mem (show n ∈ S from ⟨hn₁,hn₂,hfn⟩) W

theorem LogMoment.variation {f : ℕ → ℝ} (h : LogMoment f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a b : ℝ, 1 ≤ a → a ≤ b → |logSum f b - logSum f a| ≤ K/a := by
  let w := fun n : ℕ => ‖log n * f n‖
  have hw : Summable w := (show Summable _ from h).norm
  refine ⟨∑' n, w n,tsum_nonneg (fun n => norm_nonneg _),?_⟩
  intro a b ha hab
  have hap : 0 < a := by linarith
  rw [partial_eq hab f,logSum,steps,← Finset.sum_sub_distrib,le_div_iff₀ hap]
  refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hap.le).trans ?_
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum ?_).trans (hw.sum_le_tsum _ fun _ _ => norm_nonneg _)
  intro n _
  by_cases hn : log n ≤ a
  · rw [indicator_of_mem (mem_Ici.mpr hn),sub_self,abs_zero,zero_mul]
    exact norm_nonneg _
  have hl := lt_of_not_ge hn
  rw [indicator_of_notMem (show a ∉ Ici (log n) from hn),sub_zero]
  unfold w
  rw [norm_eq_abs,abs_mul,abs_of_pos (hap.trans hl),mul_comm]
  exact mul_le_mul_of_nonneg_right hl.le (abs_nonneg _)

end PrimeBands
