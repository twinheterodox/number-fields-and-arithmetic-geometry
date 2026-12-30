module

public import Adelic.Growth
public import Mathlib.Data.ZMod.Basic

@[expose] public section
noncomputable section
namespace Adelic.Sieve
open Finset

theorem complete (q : ℕ) [NeZero q] (f : ZMod q → ℝ) :
    (∑ n ∈ range q, f n) = ∑ z, f z := by
  apply sum_bij (fun (n : ℕ) _ => (n : ZMod q)) (fun _ _ => mem_univ _)
  · intro a ha b hb he
    have h := congrArg ZMod.val he
    rw [ZMod.val_natCast_of_lt (mem_range.mp ha), ZMod.val_natCast_of_lt (mem_range.mp hb)] at h
    exact h
  · exact fun z _ => ⟨z.val,mem_range.mpr z.val_lt,ZMod.natCast_zmod_val z⟩
  · exact fun _ _ => rfl

theorem crt {p q : ℕ} [NeZero p] [NeZero q] (hpq : p.Coprime q)
    (f : ZMod p → ℝ) (g : ZMod q → ℝ) (hf : ∑ z, f z = 0) :
    ∑ n ∈ range (p*q), f n * g n = 0 := by
  let e := ZMod.chineseRemainder hpq
  let h (z : ZMod p × ZMod q) := f z.1 * g z.2
  have he (n : ℕ) : f n * g n = h (e n) := by
    rw [map_natCast]; rfl
  simp_rw [he]
  rw [complete (p*q) (fun n => h (e n)),Fintype.sum_equiv e.toEquiv (fun z => h (e z)) h (fun _ => rfl),
    Fintype.sum_prod_type]
  simp only [h,← mul_sum,← sum_mul,hf,zero_mul]

theorem period_bound {u : ℕ} (hu : 0 < u) (f : ℕ → ℝ)
    (hp : ∀ n, f (u+n) = f n) (hz : ∑ n ∈ range u, f n = 0)
    (hf : ∀ n, f n ≤ 1) (N : ℕ) : ∑ n ∈ range N, f n ≤ (u : ℝ) := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases h : N < u
    · refine (sum_le_sum (s := range N) (fun n _ => hf n)).trans ?_
      simpa using (show (N:ℝ) ≤ u by exact_mod_cast h.le)
    · have he : N = u + (N-u) := (Nat.add_sub_of_le (not_lt.mp h)).symm
      conv_lhs => rw [he,sum_range_add,hz,zero_add]
      simp_rw [hp]
      exact ih (N-u) (by omega)

theorem mixed {p q : ℕ} [NeZero p] [NeZero q] (hpq : p.Coprime q)
    (f : ZMod p → ℝ) (g : ZMod q → ℝ) (hz : ∑ z, f z = 0)
    (hf : ∀ z, |f z| ≤ 1) (hg : ∀ z, |g z| ≤ 1) (N : ℕ) :
    ∑ n ∈ range N, f n * g n ≤ ((p*q : ℕ) : ℝ) := by
  refine period_bound (Nat.mul_pos (NeZero.pos _) (NeZero.pos _)) _
    ?_ (crt hpq f g hz) ?_ N
  · intro n
    simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,mul_zero,zero_mul,zero_add]
  · intro n
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hg _)).trans (hf _)

variable {ι : Type} [Fintype ι] {Q : ℕ} (q : ι → ℕ) [∀ i, NeZero (q i)]
    (f : ∀ i, ZMod (q i) → ℝ)

theorem second_moment (hq : ∀ i, q i ≤ Q) (hp : ∀ i j, i ≠ j → (q i).Coprime (q j))
    (hz : ∀ i, ∑ z, f i z = 0) (hf : ∀ i z, |f i z| ≤ 1) (N : ℕ) :
    ∑ n ∈ range N, (∑ i, f i n)^2 ≤
    (Fintype.card ι : ℝ)*N + (Fintype.card ι : ℝ)^2 * (Q:ℝ)^2 := by
  classical
  have h (i j : ι) :
      ∑ n ∈ range N, f i n * f j n ≤ (if i = j then (N:ℝ) else 0) + (Q:ℝ)^2 := by
    by_cases he : i = j
    · subst j
      rw [ite_eq_left rfl]
      refine le_add_of_le_of_nonneg ?_ (sq_nonneg _)
      calc
        _ ≤ ∑ _n ∈ range N, (1:ℝ) := by
          apply sum_le_sum
          intro n _
          rw [← sq,← sq_abs]
          exact pow_le_one₀ (abs_nonneg _) (hf i _)
        _ = _ := by simp
    rw [ite_eq_right he,zero_add]
    refine (mixed (hp i j he) (f i) (f j) (hz i) (hf i) (hf j) N).trans ?_
    rw [sq]
    exact_mod_cast Nat.mul_le_mul (hq i) (hq j)
  calc
    _ = ∑ i, ∑ j, ∑ n ∈ range N, f i n * f j n := by
      simp_rw [sq,sum_mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ i : ι, ∑ j : ι, ((if i = j then (N:ℝ) else 0) + (Q:ℝ)^2) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => h i j
    _ = _ := by simp only [sum_add_distrib,sum_ite_eq,mem_univ,ite_true,sum_const,
      card_univ,nsmul_eq_mul]; ring

/-- It suffices to spend a factor T from the available number of primes
and a second factor T from the length of the row. -/
theorem arithmetic {m N Q T K A : ℝ} (hm : 0 < m) (hT : 0 ≤ T)
    (h₁ : 2*K^2*T ≤ m) (h₂ : 2*K^2*T*Q^2 ≤ N)
    (h : A * m^2 ≤ K^2 * (m*N + m^2 * Q^2)) : A*T ≤ N := by
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hm)
  calc
    _ = (A * m^2)*T := by ring
    _ ≤ K^2 * (m*N + m^2 * Q^2) * T := mul_le_mul_of_nonneg_right h hT
    _ = (m*N*(2*K^2*T) + m^2*(2*K^2*T*Q^2))/2 := by ring
    _ ≤ (m*N*m + m^2*N)/2 := by
      have hN : 0 ≤ N := le_trans (by positivity) h₂
      gcongr
    _ = _ := by ring

theorem missed {T K N : ℕ} (hq : ∀ i, q i ≤ Q)
    (hp : ∀ i j, i ≠ j → (q i).Coprime (q j))
    (hz : ∀ i, ∑ z, f i z = 0) (hf : ∀ i z, |f i z| ≤ 1)
    (hm : 0 < Fintype.card ι) (h₁ : 2*K^2*T ≤ Fintype.card ι)
    (h₂ : 2*K^2*T*Q^2 ≤ N) (A : Finset ℕ) (ha : A ⊆ range N)
    (hmiss : ∀ n ∈ A, ∀ i, 1 ≤ (K:ℝ)*f i n) : A.card * T ≤ N := by
  have hl (n : ℕ) (hn : n ∈ A) :
      (Fintype.card ι : ℝ)^2 ≤ (K:ℝ)^2 * (∑ i, f i n)^2 := by
    have he := sum_le_sum (s := univ) (fun i _ => hmiss n hn i)
    rw [sum_const,card_univ,nsmul_eq_mul,mul_one,← mul_sum] at he
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) he _
  have hb : (A.card:ℝ) * (Fintype.card ι : ℝ)^2 ≤
      (K:ℝ)^2 * ((Fintype.card ι : ℝ)*N + (Fintype.card ι : ℝ)^2 * (Q:ℝ)^2) := by
    calc
      _ = ∑ _n ∈ A, (Fintype.card ι : ℝ)^2 := by simp
      _ ≤ ∑ n ∈ A, (K:ℝ)^2 * (∑ i, f i n)^2 := sum_le_sum hl
      _ ≤ ∑ n ∈ range N, (K:ℝ)^2 * (∑ i, f i n)^2 :=
        sum_le_sum_of_subset_of_nonneg ha (fun _ _ _ => by positivity)
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (second_moment q f hq hp hz hf N) (sq_nonneg _)
  have hh := arithmetic (T := (T:ℝ)) (by exact_mod_cast hm)
    (by positivity) (by exact_mod_cast h₁) (by exact_mod_cast h₂) hb
  exact_mod_cast hh

end Adelic.Sieve
