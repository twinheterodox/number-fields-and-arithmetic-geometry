module

public import Multiplicity.Base

@[expose] public section
noncomputable section
namespace Multiplicity
open Finset
variable {k : ℕ} {m : Labels k → ℕ}

theorem sum_sample : total (sample (k := k)) = firstLabel := by
  simp [total, sample]

/- An integral difference is either zero or it saturates all six visible bounds. -/
theorem saturated {w : D → ℝ}
    (bounds : ∀ a, a ≠ 0 → 0 ≤ w a ∧ w a ≤ 1)
    (diff : ∀ x, 6 * ((m 0 : ℝ) - m x) = ∑ a ∈ visible (total x), w a)
    (x : Labels k) (hx : total x ≠ 0) (a : D)
    (ha : a ∈ visible (total x)) (hp : 0 < w a) :
    m 0 = m x + 1 ∧ ∀ b ∈ visible (total x), w b = 1 := by
  have hw (b) (h : b ∈ visible (total x)) := bounds b (by
    rintro rfl
    exact (mem_filter.mp h).2 (by simp [dot]))
  have hl := hp.trans_le (single_le_sum (f := w) (fun b hb => (hw b hb).1) ha)
  have hu := sum_le_sum (s := visible (total x)) (f := w) (g := fun _ => (1 : ℝ))
    fun b hb => (hw b hb).2
  have hs : ∑ _ ∈ visible (total x), (1 : ℝ) = 6 := by simp [count_visible _ hx]
  have low : (m x : ℝ) < m 0 := by linarith [diff x]
  have high : (m 0 : ℝ) ≤ m x + 1 := by linarith [diff x]
  have he : m 0 = m x + 1 :=
    le_antisymm (by exact_mod_cast high) (Nat.succ_le_of_lt (by exact_mod_cast low))
  refine ⟨he, (sum_eq_sum_iff_of_le (g := fun _ => (1 : ℝ))
    (fun b hb => (hw b hb).2)).mp ?_⟩
  rw [← diff, hs, he]
  push_cast
  ring

theorem recover {w : D → ℝ}
    (bounds : ∀ a, a ≠ 0 → 0 ≤ w a ∧ w a ≤ 1)
    (diff : ∀ x, 6 * ((m 0 : ℝ) - m x) = ∑ a ∈ visible (total x), w a)
    (positive : 0 < w firstLabel) : law m (m sample) := by
  have hd : total (sample (k := k)) ≠ 0 := by rw [sum_sample]; decide
  obtain ⟨h0, sat⟩ := saturated bounds diff sample hd firstLabel
    (by rw [sum_sample]; decide) positive
  intro x
  split
  next hx =>
    have hz := diff x
    have hE : visible 0 = ∅ := by decide
    rw [hx, hE, sum_empty] at hz
    have : (m 0 : ℝ) = m x := by linarith
    exact (show m 0 = m x by exact_mod_cast this).symm.trans h0
  next hx =>
    obtain ⟨a, ha, hb⟩ := shared _ _ hd hx
    have := (saturated bounds diff x hx a hb (by rw [sat a ha]; norm_num)).1
    omega

theorem law_mass {s : ℕ} (h : law m s) :
    ∑ x, m x = 9 ^ k * (1 + 9 * s) := by
  let e := Fin.consEquiv (fun _ : Fin (k+1) => D)
  have hf (y : Fin k → D) : ∑ d : D, m (e (d,y)) = 1 + 9 * s := by
    have ht (d : D) : total (e (d,y)) = d + ∑ i, y i := by
      simp [total, Fin.sum_univ_succ, e]
    unfold law at h
    simp_rw [h, ht, ← eq_neg_iff_add_eq_zero]
    rw [sum_add_distrib]
    have hd : Fintype.card D = 9 := by decide
    simp [hd, add_comm]
  rw [← Fintype.sum_equiv e (fun z => m (e z)) m (fun _ => rfl),
    Fintype.sum_prod_type, sum_comm]
  have hd : Fintype.card D = 9 := by decide
  simp_rw [hf]
  simp [hd]

theorem gap {s : ℕ} (h : law m s) :
    (s = 0 ∧ ∑ x, m x = 9 ^ k) ∨
    (0 < s ∧ 10 * 9 ^ k ≤ ∑ x, m x ∧ ∀ x, 0 < m x) := by
  rw [law_mass h]
  by_cases hs : s = 0
  · left; simp [hs]
  · refine Or.inr ⟨by omega, ?_, fun x => ?_⟩
    · rw [mul_comm 10]
      exact Nat.mul_le_mul_left _ (by omega)
    · rw [h x]; omega

end Multiplicity
