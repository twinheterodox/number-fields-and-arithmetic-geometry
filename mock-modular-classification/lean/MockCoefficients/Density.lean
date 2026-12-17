module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Algebra.Ring.Periodic

@[expose] public section
noncomputable section
namespace MockCoefficients
open Finset Function


namespace Density
open Filter
open scoped Classical Topology

/-- Count the positive indices in the truncation through X. -/
def count (P : ℕ → Prop) (X : ℕ) : ℝ :=
  ∑ i ∈ range X, if P (i+1) then (1 : ℝ) else 0

def freq (P : ℕ → Prop) (X : ℕ) := count P X / X

variable {P Q : ℕ → Prop} {d X : ℕ}

theorem count_nonneg (P : ℕ → Prop) (X : ℕ) : 0 ≤ count P X :=
  sum_nonneg fun _ _ => by split <;> simp

theorem count_period (h : Periodic P d) (X : ℕ) :
    count P (X+d) = count P X + count P d := by
  unfold count
  rw [Nat.add_comm, sum_range_add, add_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [show d+i+1=i+1+d by omega, h (i+1)]

theorem periodic_limit (h : Periodic P d) (hd : 0 < d) :
    Tendsto (freq P) atTop (𝓝 (freq P d)) := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  let e (X : ℕ) := count P X - freq P d * X
  have he : Periodic e d := by
    intro X
    have hz : freq P d * d = count P d := div_mul_cancel₀ _ hd'
    simp only [e, count_period h, Nat.cast_add, mul_add, hz]
    ring
  let B := ∑ i ∈ range d, |e i|
  have hB (n : ℕ) : |e n| ≤ B := by
    rw [← he.map_mod_nat n]
    exact single_le_sum (f := fun i => |e i|) (fun _ _ => abs_nonneg _)
      (mem_range.mpr (Nat.mod_lt n hd))
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (B / ε)
  refine ⟨N+1, fun n hn => ?_⟩
  have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [Real.dist_eq]
  change |count P n / (n : ℝ) - freq P d| < ε
  rw [div_sub' hp.ne']
  rw [abs_div, abs_of_pos hp, div_lt_iff₀ hp, mul_comm (n : ℝ) (freq P d)]
  exact lt_of_le_of_lt (hB n) (by
    rw [mul_comm]
    exact (div_lt_iff₀ hε).mp (hN.trans_le (by exact_mod_cast Nat.le_of_succ_le hn)))

/-- Periodic approximations with arbitrarily small upper-density error. -/
def Approx (P : ℕ → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (Q : ℕ → Prop) (d : ℕ), 0 < d ∧ Periodic Q d ∧
    ∀ᶠ X : ℕ in atTop, |freq P X - freq Q X| ≤ ε

theorem Approx.limit (hp : Approx P) : ∃ δ : ℝ, Tendsto (freq P) atTop (𝓝 δ) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨Q,d,hd,hq,hc⟩ := hp (ε/5) (by positivity)
  have hs := (Metric.tendsto_nhds.mp (periodic_limit hq hd)) (ε/5) (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hc.and hs)
  have aux (n) (hn : N ≤ n) : dist (freq P n) (freq Q d) < 2*(ε/5) := by
    refine lt_of_le_of_lt (dist_triangle _ (freq Q n) _) ?_
    obtain ⟨h₁,h₂⟩ := hN n hn
    rw [← Real.dist_eq] at h₁
    linarith
  refine ⟨N,fun m hm n hn => lt_of_le_of_lt (dist_triangle_right _ _ (freq Q d)) ?_⟩
  linarith [aux m hm,aux n hn]

theorem multiples (d X : ℕ) :
    count (fun n => d ∣ n) X = ((X / d : ℕ) : ℝ) := by
  rw [← Nat.card_multiples, count]
  refine Eq.trans ?_ (sum_boole (R := ℝ) (fun i => d ∣ i+1) (range X))
  apply sum_congr rfl
  intro i _
  by_cases h : d ∣ i+1 <;> simp [h]

/-- A countable sieve can be bounded by its reciprocal mass. For each X
only divisors up to X affect the first X positive indices. -/
theorem sieve {T : Set ℕ} (ht : ∀ d ∈ T, 0 < d) (hX : 0 < X)
    (h : ∀ n : ℕ, 0 < n → n ≤ X → (P n ↔ Q n) ∨ ∃ d ∈ T, d ∣ n)
    {ε : ℝ} (he : ∀ s : Finset ℕ, (↑s : Set ℕ) ⊆ T → ∑ d ∈ s, (1 : ℝ) / d ≤ ε) :
    |freq P X - freq Q X| ≤ ε := by
  let s := (Icc 1 X).filter (· ∈ T)
  have hs : (↑s : Set ℕ) ⊆ T := fun _ h => (mem_filter.mp h).2
  have hX' : 0 < (X : ℝ) := by exact_mod_cast hX
  rw [freq, freq, ← sub_div, abs_div, abs_of_pos hX', div_le_iff₀ hX']
  calc
    _ ≤ ∑ d ∈ s, count (fun n => d ∣ n) X := by
      rw [count, count, ← sum_sub_distrib]
      refine le_trans (abs_sum_le_sum_abs ..) ?_
      simp only [count]
      rw [sum_comm (s := s)]
      refine sum_le_sum fun i hi => ?_
      have hi' : i+1 ≤ X := mem_range.mp hi
      rcases h (i+1) (Nat.succ_pos _) hi' with e | ⟨d,hd,dv⟩
      · simp only [e, sub_self, abs_zero]
        exact sum_nonneg fun _ _ => by split <;> simp
      have hd' : d ∈ s := mem_filter.mpr
        ⟨mem_Icc.mpr ⟨ht d hd, (Nat.le_of_dvd (Nat.succ_pos _) dv).trans hi'⟩, hd⟩
      refine le_trans ?_ (single_le_sum (f := fun j => @ite ℝ (j ∣ i+1) (Classical.propDecidable _) 1 0)
        (fun _ _ => by split <;> simp) hd')
      rw [ite_eq_left dv]
      split_ifs <;> norm_num
    _ ≤ (∑ d ∈ s, (1 : ℝ) / d) * X := by
      rw [sum_mul]
      refine sum_le_sum fun d hd => ?_
      have hdp : 0 < (d : ℝ) := by exact_mod_cast ht d (hs hd)
      rw [multiples, div_mul_eq_mul_div, one_mul, le_div_iff₀ hdp]
      exact_mod_cast Nat.div_mul_le_self X d
    _ ≤ _ := mul_le_mul_of_nonneg_right (he s hs) hX'.le

/-- Relative density in the stated progression, with no convention about
the frequency outside the progression. -/
theorem Approx.relative (h : Approx P) (q : Periodic Q d)
    (hd : 0 < d) (hne : ∃ i, 0 < i ∧ i ≤ d ∧ Q i) :
    ∃ δ : ℝ, Tendsto (fun X => count P X / count Q X) atTop (𝓝 δ) := by
  obtain ⟨i,hi,hi',hq⟩ := hne
  obtain ⟨c,hc⟩ := h.limit
  have hp : 0 < freq Q d := by
    apply div_pos _ (Nat.cast_pos.mpr hd)
    have hj : i-1 ∈ range d := mem_range.mpr (by omega)
    refine lt_of_lt_of_le ?_ (single_le_sum
      (f := fun j => if Q (j+1) then (1:ℝ) else 0)
      (fun _ _ => by split <;> simp) hj)
    simp [show i-1+1 = i by omega,hq]
  refine ⟨c / freq Q d, (hc.div (periodic_limit q hd) hp.ne').congr' ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  change (count P n / (n:ℝ)) / (count Q n / (n:ℝ)) = _
  exact div_div_div_cancel_right₀ (by exact_mod_cast (show n ≠ 0 by omega) : (n : ℝ) ≠ 0) _ _

end Density

end MockCoefficients
