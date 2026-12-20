module
public import Powers
public import Mathlib.Data.Nat.Sqrt

@[expose] public section
noncomputable section
namespace PrimeBands
open Real Filter Set

def liftSq (u : ℕ → ℝ) (n : ℕ) :=
  if n = n.sqrt ^ 2 then u n.sqrt else 0

theorem liftSq_eq (u : ℕ → ℝ) (y : ℝ) : logSum (liftSq u) y = logSum u (y/2) := by
  unfold logSum steps
  symm
  refine Finset.sum_of_injOn (fun n : ℕ => n^2) ?_ ?_ ?_ ?_
  · intro n _ m _ h
    simpa [Nat.sqrt_eq'] using congrArg Nat.sqrt h
  · intro n hn
    obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hn
    have h₃ : 2 ≤ n^2 := by nlinarith
    refine Finset.mem_Icc.mpr ⟨h₃,(cutoff _ h₃ _).mpr ?_⟩
    rw [Nat.cast_pow,log_pow]
    push_cast
    linarith [(cutoff _ h₁ _).mp h₂]
  · intro n hn hs
    obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hn
    unfold liftSq
    split
    next he =>
      exfalso
      apply hs
      have hl : 2 ≤ n.sqrt := by nlinarith
      refine ⟨n.sqrt,Finset.mem_Icc.mpr ⟨hl,(cutoff _ hl _).mpr ?_⟩,he.symm⟩
      have hh := (cutoff _ h₁ _).mp h₂
      conv_lhs at hh => rw [he,Nat.cast_pow,log_pow]
      push_cast at hh
      linarith
    rfl
  · intro n _
    simp [liftSq,Nat.sqrt_eq']

namespace LocalData

def linear (E : LocalData) (p : ℕ) :=
  if p.Prime then -(E.trace p:ℝ) * log p / p else 0

variable {E : LocalData} {c d Λ : ℕ → ℝ}

theorem Euler.moment (h : E.Euler c) :
    LogMoment (fun n => c n - E.linear n - liftSq E.second n) := by
  apply higher_powers 3 (s := 1/2) (C := 2) (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [eventually_gt_atTop (E.N^2),eventually_ge_atTop 2] with n hn hn' hne
  have hb (p : ℕ) (he : n = p^2) : ¬ p ∣ E.N := by
    intro hd
    have := Nat.le_of_dvd h.conductor hd
    nlinarith
  have hnp : ¬ n.Prime := by
    intro hp
    have hs : n ≠ n.sqrt ^ 2 := by
      intro he
      have := (Nat.dvd_prime hp).mp (show n.sqrt ∣ n by
        conv_rhs => rw [he]
        exact dvd_pow_self _ (by norm_num))
      rcases this with hh | hh <;> nlinarith
    exact hne (by simp [linear,hp,h.prime n hp,liftSq,hs])
  have hsq : liftSq E.second n = 0 := by
    unfold liftSq
    split
    next he =>
      by_cases hp : n.sqrt.Prime
      · have hh := h.square _ hp (hb _ he)
        rw [← he] at hh
        exact False.elim (hne (by rw [linear,ite_eq_right hnp,liftSq,ite_eq_left he,hh,sub_zero,sub_self]))
      · simp [second,quadratic,hp]
    rfl
  have hlin : E.linear n = 0 := by simp [linear,hnp]
  simp only [hlin,hsq,sub_zero] at hne ⊢
  obtain ⟨p,k,hp,hk,he⟩ := h.support n hn' hne
  refine ⟨?_,by rw [← sqrt_eq_rpow]; exact h.size _ hn'⟩
  have hk' : 3 ≤ k := by
    by_contra! hlt
    rcases (show k = 1 ∨ k = 2 by omega) with rfl|rfl
    · exact hnp (by simpa [he] using hp)
    · have hz := h.square _ hp (hb p he)
      apply hne
      rw [he,hz]
      simpa [he,liftSq,Nat.sqrt_eq'] using hsq
  exact ⟨p,k-3,hp.two_le,by rwa [Nat.add_sub_of_le hk']⟩

end LocalData
end PrimeBands
