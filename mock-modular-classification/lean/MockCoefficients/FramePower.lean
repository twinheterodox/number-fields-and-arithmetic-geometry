module

public import MockCoefficients.FrameRecursion

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace FrameSpan
open Finset Function
open scoped Classical

open Minors Monodromy PowerSeries
variable {K : Type} [Field K]

theorem euler_power (f : PowerSeries K) (n : ℕ) :
    euler (f^n) = n * f^(n-1) * euler f := by
  induction n with
  | zero => simp [euler_one]
  | succ n ih =>
    rw [pow_succ,euler_mul,ih,Nat.cast_succ,Nat.add_sub_cancel]
    cases n with
    | zero => simp
    | succ n => rw [Nat.add_sub_cancel,pow_succ]; ring

theorem scaled_derivative (E f : PowerSeries K) (n h : ℕ) :
    E * (euler (E^n * f) - h * (E^n * f)) - n * euler E * (E^n * f) =
      E^(n+1) * (euler f - h*f) := by
  rw [euler_mul,euler_power,pow_succ]
  cases n with
  | zero => simp
  | succ n => rw [Nat.add_sub_cancel,pow_succ]; ring

def factor (p : ℕ) (B W : PowerSeries K) := B^(p+1) * W^2
def potential (p : ℕ) (B W : PowerSeries K) :=
  B^p * ((p+1:PowerSeries K) * euler B * W + 2 * B * euler W)

theorem factor_deriv (p : ℕ) (B W : PowerSeries K) :
    euler (factor p B W) = W * potential p B W := by
  rw [factor,potential,euler_mul,euler_power,euler_power, Nat.add_sub_cancel,
    Nat.cast_succ,Nat.cast_ofNat,show (2:ℕ)-1=1 by rfl,pow_one,pow_succ B]
  ring

end FrameSpan
end MockCoefficients
