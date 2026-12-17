module

public import MockCoefficients.PolarFamily

@[expose] public section
noncomputable section
namespace MockCoefficients
open Finset Function


namespace Density
open Filter
open scoped Classical

variable {d q r : ℕ} {a : ℕ → ℂ}

theorem Abundant.undilate {P Q : ℕ → Prop} (hp : Abundant P) (hd : 0 < d)
    (h : ∀ n, 0 < n → P n → ∃ m, 0 < m ∧ n = d*m ∧ Q m) : Abundant Q := by
  obtain ⟨c,hc,he⟩ := hp
  refine ⟨c,hc,?_⟩
  filter_upwards [he] with X hx
  apply hx.trans
  rw [count_card,count_card]
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn (fun i => (i+1)/d-1) ?_ ?_
  · intro i hi
    obtain ⟨hi,hp⟩ := mem_filter.mp hi
    obtain ⟨m,hm,he,hq⟩ := h (i+1) (Nat.succ_pos i) hp
    dsimp only
    rw [he,Nat.mul_div_cancel_left _ hd]
    refine mem_filter.mpr ⟨mem_range.mpr ?_,by rwa [Nat.sub_add_cancel hm]⟩
    have hi' := mem_range.mp hi
    have := Nat.le_mul_of_pos_left m hd
    omega
  · intro i hi j hj hq
    obtain ⟨u,hu,he,_⟩ := h (i+1) (Nat.succ_pos i) (mem_filter.mp hi).2
    obtain ⟨v,hv,hf,_⟩ := h (j+1) (Nat.succ_pos j) (mem_filter.mp hj).2
    dsimp only at hq
    rw [he,hf,Nat.mul_div_cancel_left _ hd,Nat.mul_div_cancel_left _ hd] at hq
    have huv : u = v := by omega
    rw [huv] at he
    omega

def selected (a : ℕ → ℂ) (d q r : ℕ) (i : ℕ) :=
  if d ∣ i+1 ∧ (i+1)/d ≡ r [MOD q] then a ((i+1)/d-1) else 0

theorem selected_at (hd : 0 < d) {n : ℕ} (hn : 0 < n) (hr : n ≡ r [MOD q]) :
    selected a d q r (d*n-1) = a (n-1) := by
  simp [selected,Nat.sub_add_cancel (Nat.mul_pos hd hn),Nat.mul_div_cancel_left _ hd,hr]

theorem relative_selected (hd : 0 < d) (h : Abundant (transcends (selected a d q r))) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop, c ≤ relativeFreq q r (transcends a) X := by
  suffices h' : Abundant (along q r (transcends a)) from
    h'.relative (Q := fun n => n ≡ r [MOD q]) (fun _ _ h => h.1)
  apply h.undilate hd
  intro n hn ht
  unfold transcends selected at ht
  rw [Nat.sub_add_cancel hn] at ht
  split_ifs at ht with he
  · exact ⟨n/d,Nat.div_pos (Nat.le_of_dvd hn he.1) hd,(Nat.mul_div_cancel' he.1).symm,
      he.2,ht⟩
  · exact False.elim (ht (isAlgebraic_zero))

end Density

end MockCoefficients
