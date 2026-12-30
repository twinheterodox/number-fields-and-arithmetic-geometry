module

public import Adelic.Boxes
public import Mathlib.NumberTheory.Chebyshev

@[expose] public section
noncomputable section
namespace Adelic.Sieve
open Finset Filter

theorem prime_bits : ∀ᶠ m : ℕ in atTop, m.primeCounting * bits m ≤ 16*m := by
  have hh := Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ) < 1)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hh,eventually_ge_atTop 2] with m h hm
  rw [Nat.floor_natCast] at h
  have hp : 1 < (m:ℝ) := by exact_mod_cast hm
  have hlog := Real.log_pos hp
  have hl : (1:ℝ)/2 ≤ Real.log 2 := by
    have hh' := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [Real.log_inv] at hh'
    linarith
  have hu : Real.log 4 + 1 ≤ 4 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  have hb : (bits m : ℝ) ≤ 4 * Real.log m := by
    have h' : (2:ℝ) ^ Nat.log 2 m ≤ m := by
      exact_mod_cast Nat.pow_log_le_self 2 (show m ≠ 0 by omega)
    have h'' := Real.log_le_log (by positivity) h'
    rw [Real.log_pow] at h''
    have hk : (1:ℝ) ≤ Nat.log 2 m := by exact_mod_cast Nat.log_pos (by decide) hm
    unfold bits
    push_cast
    nlinarith
  rw [le_div_iff₀ hlog] at h
  have hr : (m.primeCounting:ℝ) * bits m ≤ 16*(m:ℝ) := calc
    _ ≤ (m.primeCounting : ℝ) * (4*Real.log m) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = 4*((m.primeCounting : ℝ)*Real.log m) := by ring
    _ ≤ 4*(4*(m:ℝ)) := mul_le_mul_of_nonneg_left
      (h.trans (mul_le_mul_of_nonneg_right hu (by positivity))) (by norm_num)
    _ = _ := by ring
  exact_mod_cast hr

def primesOrOne (m : ℕ) : Finset ℕ := insert 1 ((range (m+1)).filter Nat.Prime)

theorem primes_count : ∀ᶠ m : ℕ in atTop, (primesOrOne m).card * bits m ≤ 17*m := by
  filter_upwards [prime_bits,bits_power 1] with m h hb
  rw [pow_one] at hb
  have h' : (primesOrOne m).card ≤ m.primeCounting + 1 := by
    rw [Nat.primeCounting,Nat.primeCounting',Nat.count_eq_card_filter_range]
    exact card_insert_le _ _
  exact (Nat.mul_le_mul_right _ h').trans (by rw [add_mul,one_mul]; omega)

theorem quotient_large {N d : ℕ} (hd : 0 < d) (hl : d^4 ≤ N) :
    N ≤ (2*N/d^2)^2 := by
  let m := 2*N/d^2
  have hp : 0 < d^2 := Nat.pow_pos hd
  have h₁ : d^2 ≤ m := (Nat.le_div_iff_mul_le hp).mpr (by
    rw [← pow_add]; exact hl.trans (by omega))
  have h₂ : N ≤ m*d^2 := by
    have h := Nat.mod_add_div (2*N) (d^2)
    have h' := Nat.mod_lt (2*N) hp
    have h'' := (Nat.pow_le_pow_right hd (by decide : 2 ≤ 4)).trans hl
    rw [mul_comm (d^2)] at h
    change N ≤ (2*N/d^2)*d^2
    omega
  exact h₂.trans (by rw [sq m]; exact Nat.mul_le_mul_left _ h₁)

theorem uniform_count : ∀ᶠ N in atTop, ∀ d : ℕ, 0 < d → d ≤ bits N →
    (primesOrOne (2*N/d^2)).card * bits N ≤ 34*(2*N/d^2) := by
  obtain ⟨t,ht⟩ := eventually_atTop.1 primes_count
  filter_upwards [bits_power 4,eventually_ge_atTop (t^2)] with N hN hn d hd hl
  let m := 2*N/d^2
  have hm : N ≤ m^2 := quotient_large hd ((Nat.pow_le_pow_left hl 4).trans hN)
  have he : t ≤ m := le_of_not_gt fun h =>
    (not_lt_of_ge (hn.trans hm)) (Nat.pow_lt_pow_left h (by decide))
  have hb := (bits_mono hm).trans (bits_sq _)
  refine (Nat.mul_le_mul_left _ hb).trans ?_
  change (primesOrOne m).card * (2*bits m) ≤ 34*m
  linarith only [ht m he]

def products (S N d : ℕ) : Finset ℕ :=
  ((range (S+1)) ×ˢ primesOrOne (2*N/d^2)).image (fun i => d^2 * (i.1*i.2))

def few (S N : ℕ) :=
  squareTail (2*N) (bits N) ∪ (range (bits N)).biUnion (fun j => products S N (j+1))

theorem few_count (S : ℕ) : Rare 1 (fun N => (few S N : Set ℕ)) := by
  refine ⟨2+136*(S+1),?_⟩
  filter_upwards [uniform_count] with N hN
  refine ⟨few S N,Subset.rfl,?_⟩
  have hs : (∑ j ∈ range (bits N), 2*N/(j+1)^2) ≤ 4*N := by
    cases he : bits N with
    | zero => simp
    | succ m =>
      rw [sum_range_succ']
      simp only [zero_add,one_pow,Nat.div_one]
      have h := tail_sum (2*N) 1 (by decide) m
      rw [Nat.div_one] at h
      simp_rw [add_comm 1] at h
      have ht := (Nat.le_add_right _ _).trans h
      omega
  have hu : (squareTail (2*N) (bits N)).card * bits N ≤ 2*N :=
    (Nat.mul_le_mul_right _ (square_card _ _ (bits_pos N))).trans (Nat.div_mul_le_self _ _)
  have hp : ((range (bits N)).biUnion (fun j => products S N (j+1))).card * bits N ≤
      (S+1)*34*(4*N) := by
    refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
    rw [sum_mul]
    refine le_trans ?_ (Nat.mul_le_mul_left ((S+1)*34) hs)
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    refine (Nat.mul_le_mul_right _ card_image_le).trans ?_
    rw [card_product,card_range,mul_assoc,mul_assoc]
    exact Nat.mul_le_mul_left _ (hN _ (by omega) (mem_range.mp hj))
  refine (Nat.mul_le_mul_right _ (card_union_le _ _)).trans ?_
  rw [add_mul,pow_one]
  exact (Nat.add_le_add hu hp).trans (by apply le_of_eq; ring)

end Adelic.Sieve
