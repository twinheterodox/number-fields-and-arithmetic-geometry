module

public import MockCoefficients.TaylorScale

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Minors
open Finset Function Matrix Module
open scoped Classical

open PowerSeries Monodromy
variable {K : Type} [Field K] {Y D m j : ℕ} {f g B P : PowerSeries K}

theorem scale_clear (a : ℕ) (hg : Cleared Y 1 g) : Cleared Y 1 ((a:K) • g) := by
  intro n hn
  have h := hg n hn
  rw [Nat.cast_one,one_mul] at h
  rw [Nat.cast_one,one_mul,map_smul,smul_eq_mul]
  exact (isIntegral_natCast _).mul h

theorem cut_scale_mul (x : K) (g : PowerSeries K)
    {f u : PowerSeries K} (he : ∀ n ≤ Y, coeff n f = coeff n u) :
    cut Y (x • (g*f)) = cut Y (x • (g*u)) := by
  funext n
  rw [cut,cut,map_smul,map_smul,coeff_mul,coeff_mul]
  congr 1
  refine sum_congr rfl fun p hp => ?_
  rw [he p.2 ((le_of_add_le_right (mem_antidiagonal.mp hp).le).trans
    (Nat.le_of_lt_succ n.isLt))]

theorem row_residual (D : ℕ) (hj : j ≤ m) (z : K)
    (he : ∀ n ≤ Y, coeff n (((D:K)^j) • f^j - P) = z * coeff n B)
    (hg : Cleared Y 1 g) (hb : Cleared Y 1 B) :
    ∃ R : PowerSeries K, Cleared Y 1 R ∧
      cut Y (((D^m:ℕ):K) • (g*f^j) - z • R) =
        cut Y (((D:K)^(m-j)) • (g*P)) := by
  have hh := hg.mul hb
  rw [one_mul] at hh
  refine ⟨((D:K)^(m-j)) • (g*B),?_,?_⟩
  · rw [← Nat.cast_pow]
    exact scale_clear _ hh
  have ha : ∀ n ≤ Y, coeff n (((D:K)^j) • f^j - z • B) = coeff n P := by
    intro n hn
    have h := he n hn
    simp only [map_sub,map_smul,smul_eq_mul] at h ⊢
    rw [← h,sub_sub_cancel]
  rw [← cut_scale_mul ((D:K)^(m-j)) g ha]
  rw [mul_sub,mul_smul_comm,mul_smul_comm,smul_sub,smul_smul ((D:K)^(m-j)) ((D:K)^j),← pow_add,Nat.sub_add_cancel hj,
    Nat.cast_pow,smul_comm ((D:K)^(m-j)) z]

end Minors
end MockCoefficients
