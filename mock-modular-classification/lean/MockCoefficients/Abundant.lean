module

public import MockCoefficients.APCount

@[expose] public section
noncomputable section
namespace MockCoefficients
open Finset Function


namespace Density
open Filter
open scoped Classical Topology

/-- A uniform positive lower bound for the proportion of positive
integers that satisfy a predicate, once X is sufficiently large. -/
def Abundant (P : ℕ → Prop) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop, c * X ≤ count P X

def indices (P : ℕ → Prop) (X : ℕ) := (range X).filter fun i => P (i+1)

theorem count_card (P : ℕ → Prop) (X : ℕ) : count P X = #(indices P X) :=
  sum_boole _ _

variable {u M A : ℕ} {T : Set ℕ} {P Q : ℕ → Prop}

theorem count_mono (h : ∀ n, 0 < n → P n → Q n) (X) : count P X ≤ count Q X := by
  rw [count_card,count_card]
  exact Nat.cast_le.mpr (card_le_card (monotone_filter_right _ (fun i _ hi =>
    h (i+1) (Nat.succ_pos i) hi)))

theorem Abundant.mono (hp : Abundant P) (h : ∀ n, 0 < n → P n → Q n) : Abundant Q := by
  obtain ⟨c,hc,he⟩ := hp
  exact ⟨c,hc,he.mono fun X hX => hX.trans (count_mono h X)⟩

theorem Abundant.relative (hp : Abundant P) (h : ∀ n, 0 < n → P n → Q n) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop, c ≤ count P X / count Q X := by
  obtain ⟨c,hc,he⟩ := hp
  refine ⟨c,hc,?_⟩
  filter_upwards [he,eventually_ge_atTop 1] with X hX h₁
  have hx : 0 < (X : ℝ) := Nat.cast_pos.mpr h₁
  have hq := (lt_of_lt_of_le (mul_pos hc hx) hX).trans_le (count_mono h X)
  have ht : count Q X ≤ X := by
    rw [count_card]
    exact Nat.cast_le.mpr ((card_filter_le ..).trans_eq (card_range X))
  exact (le_div_iff₀ hq).mpr ((mul_le_mul_of_nonneg_left ht hc.le).trans hX)

theorem Abundant.of_block (hm : 0 < M) {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ X : ℕ in atTop, c * X ≤ count P (M * X)) : Abundant P := by
  have hm' : (0:ℝ) < M := Nat.cast_pos.mpr hm
  refine ⟨c / (2*M),by positivity,?_⟩
  filter_upwards [(Nat.tendsto_div_const_atTop hm.ne').eventually h, eventually_ge_atTop M]
    with X hX hx
  have hc' : count P (M * (X/M)) ≤ count P X := by
    rw [count_card,count_card]
    exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (range_mono (Nat.mul_div_le X M))))
  refine le_trans ?_ (hX.trans hc')
  have hq : 1 ≤ X / M := Nat.div_pos hx hm
  have hle : X ≤ M * (2*(X/M)) := le_trans (Nat.lt_mul_div_succ X hm).le
    (Nat.mul_le_mul_left _ (by omega))
  have hle' : (X:ℝ) ≤ M * (2*(↑(X/M : ℕ) : ℝ)) := by exact_mod_cast hle
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0:ℝ) < 2*M)]
  exact (mul_le_mul_of_nonneg_left hle' hc.le).trans_eq (by ring)

theorem Thin.transport (ht : Thin T) (hpos : ∀ d ∈ T, 1 < d) (ha : 0 < A) (hu : 0 < u)
    (h : ∀ m : ℕ, 0 < m → m ≡ 1 [MOD A] → (∀ d ∈ T, ¬ d ∣ m) → P (u*m)) :
    Abundant P := by
  obtain ⟨M,hm,hd,he⟩ := ht.many hpos ha
  apply Abundant.of_block (Nat.mul_pos hu hm) (show (0:ℝ) < 1/4 by norm_num)
  filter_upwards [he] with X hX
  rw [one_div,inv_mul_eq_div,count_card]
  refine hX.trans (Nat.cast_le.mpr ?_)
  refine card_le_card_of_injOn (fun i => u*(M*i+1)-1) ?_ ?_
  · intro i hi
    obtain ⟨hx,ht⟩ := mem_filter.mp hi
    have hi' : M*i+1 ≤ M*X := Nat.mul_lt_mul_of_pos_left (mem_range.mp hx) hm
    have hb := Nat.mul_le_mul_left u hi'
    rw [← mul_assoc] at hb
    have h₀ : 0 < u * (M*i+1) := Nat.mul_pos hu (Nat.succ_pos _)
    exact mem_filter.mpr ⟨mem_range.mpr (show u*(M*i+1)-1 < u*M*X by omega),by
      rw [Nat.sub_add_cancel h₀]
      exact h (M*i+1) (Nat.succ_pos _) (Nat.ModEq.modulus_mul_add.of_dvd hd) ht⟩
  intro i hi j hj e
  have hi' : 0 < u*(M*i+1) := Nat.mul_pos hu (Nat.succ_pos _)
  have hj' : 0 < u*(M*j+1) := Nat.mul_pos hu (Nat.succ_pos _)
  change u*(M*i+1)-1 = u*(M*j+1)-1 at e
  exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_right_cancel
    (Nat.eq_of_mul_eq_mul_left hu (show u*(M*i+1) = u*(M*j+1) by omega)))

end Density

end MockCoefficients
