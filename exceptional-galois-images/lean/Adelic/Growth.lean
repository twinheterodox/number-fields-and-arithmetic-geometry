module

public import Adelic.Encoding
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pi

@[expose] public section
namespace Adelic
open Filter

theorem bits_pos (N : ℕ) : 0 < bits N := Nat.succ_pos _

theorem below_bits (N : ℕ) : N < 2 ^ bits N := Nat.lt_pow_succ_log_self (by decide) _

theorem bits_atTop : Tendsto bits atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop (2^b)] with n hn
  exact (Nat.le_log_of_pow_le (by decide) hn).trans (Nat.le_succ _)

theorem bits_sq (N : ℕ) : bits (N^2) ≤ 2*bits N := by
  have h := Nat.pow_lt_pow_left (below_bits N) (by decide : 2 ≠ 0)
  rw [← pow_mul,mul_comm (bits N)] at h
  exact Nat.log_lt_of_lt_pow' (Nat.mul_pos (by decide : 0 < 2) (bits_pos N)).ne' h

theorem log_bound {N : ℕ} (h : 0 < N) : Real.log N ≤ (bits N : ℝ) := by
  have hh : (N : ℝ) < 2 ^ bits N := by exact_mod_cast below_bits N
  have h₁ := Real.log_le_log (by exact_mod_cast h : 0 < (N : ℝ)) hh.le
  rw [Real.log_pow] at h₁
  have h₂ : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  exact h₁.trans (mul_le_of_le_one_right (by positivity) h₂)

theorem bits_power (k : ℕ) : ∀ᶠ n in atTop, (bits n)^k ≤ n := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1:ℝ) < 2)
  have hf := ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))
  filter_upwards [bits_atTop.eventually hf,eventually_gt_atTop 0] with n hn hn'
  change (bits n : ℝ)^k / 2^(bits n) < 1/2 at hn
  rw [div_lt_div_iff₀ (by positivity) (by norm_num),one_mul] at hn
  have he : bits n ^ k * 2 < 2 ^ bits n := by exact_mod_cast hn
  unfold bits at he ⊢
  rw [pow_succ] at he
  exact (Nat.lt_of_mul_lt_mul_right he).le.trans (Nat.pow_log_le_self _ hn'.ne')

/-- A bound by some fixed power of the binary length. -/
def Slow (f : ℕ → ℕ) : Prop := ∃ k : ℕ, ∀ᶠ n in atTop, f n ≤ bits n ^ k

namespace Slow

variable {f g : ℕ → ℕ}

theorem const (a : ℕ) : Slow (fun _ => a) :=
  ⟨1,by simpa using bits_atTop.eventually (eventually_ge_atTop a)⟩

theorem length : Slow bits := ⟨1,by simp⟩

theorem mono (hg : Slow g) (h : ∀ᶠ n in atTop, f n ≤ g n) : Slow f := by
  obtain ⟨k,hk⟩ := hg
  exact ⟨k,h.mp (hk.mono fun _ hn h' => h'.trans hn)⟩

theorem mul (hf : Slow f) (hg : Slow g) : Slow fun n => f n * g n := by
  obtain ⟨k,hk⟩ := hf
  obtain ⟨l,hl⟩ := hg
  refine ⟨k+l,?_⟩
  filter_upwards [hk,hl] with n hn hn'
  rw [pow_add]
  exact Nat.mul_le_mul hn hn'

theorem pow (hf : Slow f) (k : ℕ) : Slow fun n => f n ^ k := by
  obtain ⟨l,hl⟩ := hf
  exact ⟨l*k,hl.mono fun n hn => by rw [pow_mul]; exact Nat.pow_le_pow_left hn k⟩

theorem add (hf : Slow f) (hg : Slow g) : Slow fun n => f n + g n := by
  obtain ⟨k,hk⟩ := hf
  obtain ⟨l,hl⟩ := hg
  refine ⟨(k+l)+1,?_⟩
  filter_upwards [hk,hl,bits_atTop.eventually (eventually_ge_atTop 2)] with n hn hn' h
  rw [pow_succ]
  have h₁ := hn.trans (Nat.pow_le_pow_right (bits_pos n) (Nat.le_add_right k l))
  have h₂ := hn'.trans (Nat.pow_le_pow_right (bits_pos n) (Nat.le_add_left l k))
  exact le_trans (by omega) (Nat.mul_le_mul_left _ h)

theorem small (hf : Slow f) : ∀ᶠ n in atTop, f n ≤ n := by
  obtain ⟨k,hk⟩ := hf
  filter_upwards [hk,bits_power k] with n hn ht using hn.trans ht

theorem savings (hf : Slow f) : ∀ᶠ n in atTop, f n * bits n ≤ n :=
  (hf.mul length).small

theorem lengthBound_slow : Slow lengthBound := by
  apply ((const 5).add ((const 4).mul length)).mono
  filter_upwards with n
  have h : 2 * scale n < 2 ^ (5+4*bits n) := by
    have hh := Nat.pow_lt_pow_left (below_bits n) (by decide : 4 ≠ 0)
    rw [pow_add,mul_comm 4 (bits n),pow_mul]
    rw [show 2*scale n = 2^5*n^4 by unfold scale; ring]
    exact Nat.mul_lt_mul_of_pos_left hh (by decide)
  exact Nat.log_lt_of_lt_pow' (by omega : 5+4*bits n ≠ 0) h

theorem cap_slow (S : ℕ) : Slow (cap S) :=
  (const S).mul (((length.mul length).mul length).pow 3)

theorem budget_slow (S : ℕ) : Slow (budget S) := by
  have h : Slow (fun n => bits (scale n)) := lengthBound_slow.mono
    (Eventually.of_forall fun n => bits_mono (Nat.le_mul_of_pos_left _ (by decide)))
  exact ((const S).mul (((h.mul h).mul h).pow 3)).pow 2

theorem enough (S : ℕ) : ∀ᶠ n in atTop, Large S n := by
  filter_upwards [((cap_slow S).pow 2).small,(((budget_slow S).pow 2).add (const 1)).small]
    with n h₁ h₂ using ⟨h₁,Nat.le_sub_one_of_lt h₂⟩

theorem words (S : ℕ) :
    Slow fun N => Fintype.card (Branch → RatioWord (budget S N) (lengthBound N)) := by
  let h := ((budget_slow S).add (const 1)).mul lengthBound_slow
  have hs := ((const 2).mul (h.mul h)).pow (Fintype.card Branch)
  apply hs.mono
  filter_upwards with n
  rw [Fintype.card_fun]
  change Fintype.card (Bool × (Fin (budget S n+1) × Fin (lengthBound n)) ×
    (Fin (budget S n+1) × Fin (lengthBound n))) ^ _ ≤ _
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,le_refl]

end Slow

theorem records_bound (S : ℕ) :
    ∀ᶠ N in atTop, Fintype.card (Record S N) * bits N ≤ 3*N*N := by
  filter_upwards [(Slow.words S).savings,eventually_gt_atTop 0] with N h hN
  rw [Fintype.card_prod,Fintype.card_fin,mul_assoc]
  exact Nat.mul_le_mul (by omega) h

end Adelic
