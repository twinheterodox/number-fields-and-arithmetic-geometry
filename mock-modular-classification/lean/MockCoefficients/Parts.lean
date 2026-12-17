module

public import MockCoefficients.ClassDensity

@[expose] public section
noncomputable section
namespace MockCoefficients
open Finset Function


namespace Density

variable {p n m : ℕ} {S : Finset ℕ}

theorem part_pos (hs : ∀ p ∈ S, Nat.Prime p) (n) : 0 < part S n :=
  prod_pos fun p hp => pow_pos (hs p hp).pos _

theorem part_val (hs : ∀ p ∈ S, Nat.Prime p) (n p : ℕ) :
    (part S n).factorization p = if p ∈ S then n.factorization p else 0 := by
  unfold part
  rw [Nat.factorization_prod_apply (fun q hq => pow_ne_zero _ (hs q hq).ne_zero)]
  refine Eq.trans (sum_congr rfl (g := fun q => if q = p then n.factorization q else 0) ?_) ?_
  · intro q hq
    rw [(hs _ hq).factorization_pow,Finsupp.single_apply]
  simp

theorem part_dvd_self (hs : ∀ p ∈ S, Nat.Prime p) (hn : 0 < n) : part S n ∣ n := by
  apply (Nat.factorization_le_iff_dvd (part_pos hs n).ne' hn.ne').mp
  intro p
  rw [part_val hs]
  split <;> simp

theorem rest_val (hs : ∀ p ∈ S, Nat.Prime p) (hn : 0 < n) (p : ℕ) :
    (n / part S n).factorization p = if p ∈ S then 0 else n.factorization p := by
  rw [Nat.factorization_div (part_dvd_self hs hn), Finsupp.tsub_apply,part_val hs]
  split <;> simp

theorem rest_pos (hs : ∀ p ∈ S, Nat.Prime p) (hn : 0 < n) : 0 < n / part S n :=
  Nat.div_pos (Nat.le_of_dvd hn (part_dvd_self hs hn)) (part_pos hs _)

theorem rest_avoids (hs : ∀ p ∈ S, Nat.Prime p) (hn : 0 < n) (hp : p ∈ S) :
    ¬p ∣ n / part S n := by
  rw [(hs p hp).dvd_iff_one_le_factorization (rest_pos hs hn).ne',rest_val hs hn,ite_eq_left hp]
  exact Nat.not_succ_le_zero _

theorem part_support (hs : ∀ p ∈ S, Nat.Prime p) (n : ℕ) (hp : Nat.Prime p)
    (h : p ∣ part S n) : p ∈ S := by
  rw [hp.dvd_iff_one_le_factorization (part_pos hs _).ne',part_val hs] at h
  by_contra he
  simp [he] at h

theorem part_coprime (hs : ∀ p ∈ S, Nat.Prime p) (hn : 0 < n) :
    Nat.Coprime (part S n) (n / part S n) :=
  Nat.coprime_of_dvd fun _ hp h => rest_avoids hs hn (part_support hs n hp h)

theorem mult_ne {f : ArithmeticFunction ℂ} (hf : f.IsMultiplicative) (hn : 0 < n) :
    f n ≠ 0 ↔ ∀ p : ℕ, Nat.Prime p → f (p ^ n.factorization p) ≠ 0 := by
  rw [hf.multiplicative_factorization _ hn.ne',Finsupp.prod,prod_ne_zero_iff]
  constructor
  · intro h p hp
    by_cases e : n.factorization p = 0
    · simp [e,hf.map_one]
    exact h p (Finsupp.mem_support_iff.mpr e)
  intro h p hp
  exact h p (Nat.prime_of_mem_primeFactors hp)

theorem mult_rest {f : ArithmeticFunction ℂ} (hf : f.IsMultiplicative)
    (hs : ∀ p ∈ S, Nat.Prime p) (hn : 0 < n) :
    f (n / part S n) ≠ 0 ↔ survives S f n := by
  rw [mult_ne hf (rest_pos hs hn)]
  constructor
  · intro h p hp he
    simpa only [rest_val hs hn, ite_eq_right he] using h p hp
  intro h p hp
  rw [rest_val hs hn]
  split
  · simp [hf.map_one]
  exact h _ hp ‹_›

end Density

end MockCoefficients
