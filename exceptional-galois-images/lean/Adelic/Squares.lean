module

public import Adelic.Growth

@[expose] public section
namespace Adelic
open Finset Filter

/-- A telescoping estimate in natural numbers, including all rounding. -/
theorem square_step (N j : ℕ) (hj : 0 < j) :
    N/(j+1)^2 + N/(j+1) ≤ N/j := by
  have h₁ : N/(j+1)^2 * (j+1) ≤ N/(j+1) := by
    apply (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr
    rw [mul_assoc,← sq]
    exact Nat.div_mul_le_self _ _
  apply (Nat.le_div_iff_mul_le hj).mpr
  rw [add_mul]
  have h₂ := Nat.div_mul_le_self N (j+1)
  rw [mul_add,mul_one] at h₁ h₂
  linarith only [h₁,h₂,Nat.zero_le (N/(j+1)^2)]

theorem tail_sum (N t : ℕ) (ht : 0 < t) (m : ℕ) :
    (∑ i ∈ range m, N/(t+i+1)^2) + N/(t+m) ≤ N/t := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,add_assoc,← Nat.add_assoc t m 1]
    exact (Nat.add_le_add_left (square_step N (t+m) (by omega)) _).trans ih

def squareTail (N t : ℕ) : Finset ℕ :=
  (range N).biUnion fun i =>
    (range (N/(t+i+1)^2)).image (fun k => (k+1)*(t+i+1)^2)

theorem square_card (N t : ℕ) (ht : 0 < t) : (squareTail N t).card ≤ N/t := by
  unfold squareTail
  refine card_biUnion_le.trans (le_trans ?_
    ((Nat.le_add_right _ _).trans (tail_sum N t ht N)))
  apply sum_le_sum
  intro i _
  exact card_image_le.trans (card_range _).le

theorem in_tail {n N t : ℕ} (hn : 0 < n) (hN : n ≤ N) (h : ¬Short t n) :
    n ∈ squareTail N t := by
  unfold Short at h
  push Not at h
  obtain ⟨j,hj,hj'⟩ := h
  have hp : 0 < j := by omega
  have hl : j ≤ N := (Nat.le_self_pow (by decide : 2 ≠ 0) j).trans
    ((Nat.le_of_dvd hn hj).trans hN)
  refine mem_biUnion.mpr ⟨j-t-1,mem_range.mpr (by omega),?_⟩
  rw [show t+(j-t-1)+1 = j by omega]
  have hd := Nat.div_mul_cancel hj
  have hv : 0 < n / j^2 := Nat.div_pos (Nat.le_of_dvd hn hj) (Nat.pow_pos hp)
  have hle : n/j^2 ≤ N/j^2 := Nat.div_le_div_right hN
  exact mem_image.mpr ⟨n/j^2-1,mem_range.mpr (by omega),by rw [Nat.sub_add_cancel hv,hd]⟩

/-- Possible exceptional absolute values, including the initial segment. -/
def badValues (N : ℕ) : Finset ℕ :=
  range (2*(N / bits N)+1) ∪ squareTail (2*N) (bits N / 2)

theorem bad_card : ∀ᶠ N in atTop, (badValues N).card * bits N ≤ 9*N := by
  filter_upwards [bits_atTop.eventually (eventually_ge_atTop 2),bits_power 1] with N hb hh
  rw [pow_one] at hh
  have hd : 0 < bits N / 2 := by omega
  have h : (badValues N).card ≤ 2*(N / bits N)+1 + 2*N/(bits N / 2) := by
    refine (card_union_le _ _).trans (Nat.add_le_add ?_ (square_card _ _ hd))
    rw [card_range]
  have he : 2*N/(bits N/2) * bits N ≤ 3*(2*N) := by
    have hi := Nat.mul_le_mul_left (2*N/(bits N/2)) (show bits N ≤ 3*(bits N/2) by omega)
    rw [mul_left_comm] at hi
    exact hi.trans (Nat.mul_le_mul_left 3 (Nat.div_mul_le_self _ _))
  refine (Nat.mul_le_mul_right _ h).trans ?_
  rw [add_mul,add_mul,one_mul,mul_assoc]
  have := Nat.div_mul_le_self N (bits N)
  omega

/-- If height is at least √N, binary lengths lose at most a factor two.
Below √N all three entries are in the small initial segment. -/
theorem bad_controls (S : ℕ) : ∀ᶠ N in atTop, ∀ x : ℚ, ht x ≤ N → Valid x →
    size x .zero ∉ badValues N →
    (∀ i, size x i ∉ badValues N ∨ Short (bits (ht x)) (size x i)) → Kept S x := by
  obtain ⟨u,hu⟩ := eventually_atTop.mp (Slow.enough S)
  filter_upwards [eventually_ge_atTop (u^2),bits_power 2] with N hu' hb
  intro x hx hv hzero h
  have hs : N ≤ (ht x)^2 := by
    by_contra! hn
    have he : ht x ≤ N / bits N := by
      apply (Nat.le_div_iff_mul_le (bits_pos N)).mpr
      have hh := Nat.mul_le_mul hn.le hb
      rw [← mul_pow,← sq N] at hh
      exact le_of_not_gt fun hlt => (Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)).not_ge hh
    exact hzero (mem_union_left _ (mem_range.mpr (Nat.lt_succ_of_le
      ((size_le _ _).trans (Nat.mul_le_mul_left 2 he)))))
  have hu'' : u ≤ ht x :=
    le_of_not_gt fun ht => (Nat.pow_lt_pow_left ht (by decide : 2 ≠ 0)).not_ge (hu'.trans hs)
  refine ⟨hv,hu _ hu'',?_⟩
  intro i
  by_cases hi : size x i ∈ badValues N
  · exact (h i).resolve_left (not_not.mpr hi)
  intro j hj
  have hh := (bits_mono hs).trans (bits_sq _)
  by_contra! hgt
  have hn : ¬ Short (bits N / 2) (size x i) := fun h₀ => by
    have := h₀ j hj
    omega
  exact hi (mem_union_right _ (in_tail (hv i) ((size_le _ _).trans (Nat.mul_le_mul_left 2 hx)) hn))

end Adelic
