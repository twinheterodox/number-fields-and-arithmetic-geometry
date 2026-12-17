module

public import MockCoefficients.FramePower

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace FrameSpan
open Finset Function
open scoped Classical

open Minors Monodromy PowerSeries
variable {K : Type} [Field K] [CharZero K] {v : (PowerSeries K)ˣ} {P N : PowerSeries K}

def packet (v : (PowerSeries K)ˣ) (p h : ℕ) (B W f : PowerSeries K) (n : ℕ) :=
  factor p B W ^ n * exactPart v h f n

theorem packet_rule (hv : X * v.val * P = N) (hw : wr P N ≠ 0)
    (p h n : ℕ) (B f : PowerSeries K) :
    let W := wr P N
    let R := packet v p h B W f
    (n+1:PowerSeries K) * R (n+1) =
      N*P*(B^(p+1)*W*(euler (R n) - h * R n) - n * potential p B W * R n)
        - n * factor p B W * R n := by
  intro W R
  let E := factor p B W
  have he : E = W * (B^(p+1)*W) := by unfold E factor; ring
  have hd : euler E = W * potential p B W := factor_deriv _ _ _
  have ht := scaled_derivative E (exactPart v h f n) n h
  rw [hd] at ht
  have hs := exact_rule hv h n f
  change N*P*_ = W*_ at hs
  apply mul_left_cancel₀ (show W ≠ 0 from hw)
  change W * ((n+1:PowerSeries K) * (E^(n+1)*exactPart v h f (n+1))) =
    W * (N*P*(B^(p+1)*W*(euler (E^n*exactPart v h f n) - h * (E^n*exactPart v h f n)) -
    n * potential p B W * (E^n*exactPart v h f n)) - n * E * (E^n*exactPart v h f n))
  rw [pow_succ E] at ht ⊢
  nth_rw 1 [he] at ht
  linear_combination -N*P * ht - E^n * E * hs

end FrameSpan
end MockCoefficients
