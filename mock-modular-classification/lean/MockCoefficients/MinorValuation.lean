module

public import MockCoefficients.MinorRows

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Minors
open Finset Function Matrix Module
open scoped Classical

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]

theorem det_power {A B : Matrix I I K} {S : Submodule K (I → K)}
    (hs : ∀ i, A.row i ∈ S)
    (hA : ∀ i j, IsIntegral ℤ (A i j)) (hB : ∀ i j, IsIntegral ℤ (B i j))
    {c : K} (hc : IsIntegral ℤ c) (hn : c ≠ 0)
    {k : ℕ} (hk : finrank K S + k ≤ Fintype.card I) :
    IsIntegral ℤ ((A + c • B).det / c ^ k) := by
  rw [mixed_det,div_eq_mul_inv,Finset.sum_mul]
  apply IsIntegral.sum
  intro s _
  rw [← div_eq_mul_inv,mixed_scale]
  by_cases he : (mixRows s A B).det = 0
  · rw [he,mul_zero,zero_div]
    exact isIntegral_zero
  have hle : k ≤ sᶜ.card := by
    have hcard := mixed_limit he hs
    rw [Finset.card_compl]
    omega
  rw [mul_div_right_comm,div_eq_mul_inv,← pow_sub₀ _ hn hle]
  exact (hc.pow _).mul (mixed_integral hA hB s)

/-- After clearing denominators, all rows share a common low-dimensional
approximation modulo the specified power. -/
def Approximated (M : Matrix I I K) (D q e k : ℕ) :=
  ∃ (A B : Matrix I I K) (S : Submodule K (I → K)),
    (D:K) • M = A + (q:K)^e • B ∧
    (∀ i j, IsIntegral ℤ (A i j)) ∧ (∀ i j, IsIntegral ℤ (B i j)) ∧
    (∀ i, A.row i ∈ S) ∧ finrank K S + k ≤ Fintype.card I

theorem Approximated.integral [CharZero K] {M : Matrix I I K} {D q e k : ℕ}
    (h : Approximated M D q e k) (hq : 0 < q) :
    IsIntegral ℤ ((D:K)^(Fintype.card I) * M.det / (q:K)^(e*k)) := by
  obtain ⟨A,B,S,he,hA,hB,hs,hk⟩ := h
  rw [← Matrix.det_smul,he,pow_mul]
  exact det_power hs hA hB ((isIntegral_natCast q).pow _) (pow_ne_zero _
    (Nat.cast_ne_zero.mpr hq.ne')) hk

end Minors
end MockCoefficients
