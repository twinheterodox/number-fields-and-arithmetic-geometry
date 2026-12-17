module

public import MockCoefficients.FrameEuler

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace FrameSpan
open Finset Function
open scoped Classical

open Minors Monodromy PowerSeries
variable {K : Type} [Field K]

theorem binomial_step (k : ℤ) (n : ℕ) :
    ((n:ℤ)+1) * Ring.choose k (n+1) = Ring.choose k n * (k-n) := by
  simpa only [Nat.succ_eq_add_one,Nat.choose_succ_self_right,nsmul_eq_mul,Nat.cast_succ,Nat.add_sub_cancel_left,
    Ring.choose_one_right] using Ring.choose_smul_choose k (Nat.le_succ n)

theorem euler_term (v : (PowerSeries K)ˣ) (h m : ℕ) (c : K) :
    v.val * (euler (localTerm v h m c) - h * localTerm v h m c) =
      (↑((m:ℤ)-h):PowerSeries K) * localTerm v h m c * (v.val + euler v.val) := by
  rw [localTerm,euler_mul,euler_mul,euler_const,euler_X_pow]
  have he := euler_zpow v ((m:ℤ)-h)
  simp only [Int.cast_sub,Int.cast_natCast] at he ⊢
  linear_combination C c * X^m * he

theorem euler_quotient (v : (PowerSeries K)ˣ) {P N : PowerSeries K}
    (he : X * v.val * P = N) :
    v.val * (P * euler N - N * euler P) = N * P * (v.val + euler v.val) := by
  rw [← he,euler_mul,euler_mul,euler_X]
  ring

end FrameSpan
end MockCoefficients
