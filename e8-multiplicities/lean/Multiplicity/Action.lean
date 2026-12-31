module

public import Multiplicity.Witness

@[expose] public section
noncomputable section
namespace Multiplicity
open Finset

variable {j : ℕ}

theorem Action.bound (u : Action j) (r) : u.trace r ≤ u.dim := by
  have h (t) : (u.eigen t ^ r).re ≤ 1 :=
    (Complex.re_le_norm _).trans_eq (by rw [norm_pow, u.unitary, one_pow])
  simpa [trace] using sum_le_card_nsmul univ (fun t => (u.eigen t ^ r).re) 1 (fun t _ => h t)

theorem Action.identity (u : Action j) {r} (hr : j ∣ r) : u.trace r = u.dim := by
  obtain ⟨a,rfl⟩ := hr
  simp [trace, pow_mul, u.period]

theorem Action.project (u : Action j) {i} (hi : i ∣ j) :
    ∑ r ∈ range (j/i), u.trace (i*r) = (j/i : ℕ) * (u.fixed i : ℝ) := by
  unfold trace fixed
  rw [sum_comm, ← sum_boole, mul_sum]
  apply sum_congr rfl
  intro t _
  simp_rw [pow_mul]
  by_cases ht : u.eigen t ^ i = 1
  · simp [ht]
  · have h := geom_sum_mul (u.eigen t ^ i) (j/i)
    rw [← pow_mul, Nat.mul_div_cancel' hi, u.period, sub_self] at h
    have hz := (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr ht)
    rw [← Complex.re_sum, hz]
    simp [ht]

variable {n : ℕ}

theorem Tower.split (u : Tower n) (h : 0 < (u.space n).dim) : u.splitCusp := by
  refine ⟨⟨0,h⟩, fun v => ?_, u.realZero n dvd_rfl _⟩
  rw [u.norm n dvd_rfl, Nat.mod_eq_zero_of_dvd (dvd_mul_right _ _), u.neutral]

end Multiplicity
