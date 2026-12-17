module

public import MockCoefficients.FrameLog

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace FrameSpan
open Finset Function
open scoped Classical

open Minors Monodromy PowerSeries
variable {K : Type} [Field K] [CharZero K] {v : (PowerSeries K)ˣ} {P N : PowerSeries K}

def nextPart (v : (PowerSeries K)ˣ) (h n : ℕ) (f : PowerSeries K) :=
  C ((n+1:K)⁻¹) * (velocity v * (euler f - h * f) - n * f)

def exactPart (v : (PowerSeries K)ˣ) (h : ℕ) (f : PowerSeries K) : ℕ → PowerSeries K
  | 0 => f
  | n+1 => nextPart v h n (exactPart v h f n)

theorem inverse_step (K : Type) [Field K] [CharZero K] (n : ℕ) :
    C ((n+1:K)⁻¹) * (n+1:PowerSeries K) = 1 := by
  rw [← map_natCast (C (R := K)),← map_one (C (R := K)),← map_add,← map_mul,
    inv_mul_cancel₀ (by exact_mod_cast Nat.succ_ne_zero n : (n:K)+1 ≠ 0)]

theorem next_eq (v : (PowerSeries K)ˣ) (h M n : ℕ) (c : ℕ → K) :
    part v h M c (n+1) = nextPart v h n (part v h M c n) := by
  rw [nextPart,← part_velocity,← mul_assoc,inverse_step,one_mul]

omit [CharZero K] in
theorem Agree.next {Y : ℕ} {f g : PowerSeries K} (he : Agree Y f g)
    (v : (PowerSeries K)ˣ) (h n : ℕ) :
    Agree Y (nextPart v h n f) (nextPart v h n g) :=
  (agree_self _).mul (((agree_self _).mul (he.euler.sub ((agree_self _).mul he))).sub
    ((agree_self _).mul he))

theorem agree_exact {Y h M : ℕ} {c : ℕ → K} {f : PowerSeries K}
    (he : Agree Y (reexpand v h M c) f) (n : ℕ) :
    Agree Y (part v h M c n) (exactPart v h f n) := by
  induction n with
  | zero => rw [part_zero,exactPart]; exact he
  | succ n ih =>
    rw [next_eq,exactPart]
    exact ih.next _ _ _

theorem exact_rule (hv : X * v.val * P = N) (h n : ℕ) (f : PowerSeries K) :
    N*P*(euler (exactPart v h f n) - h * exactPart v h f n) =
      wr P N * ((n+1:PowerSeries K) * exactPart v h f (n+1) + n * exactPart v h f n) := by
  rw [exactPart,nextPart,← mul_assoc (n+1:PowerSeries K),
    mul_comm (n+1:PowerSeries K),inverse_step,one_mul,sub_add_cancel,← mul_assoc,
    velocity_rule hv]

end FrameSpan
end MockCoefficients
