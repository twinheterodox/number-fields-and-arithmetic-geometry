module

public import MockCoefficients.FrameTerm

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace FrameSpan
open Finset Function
open scoped Classical

open Minors Monodromy PowerSeries
variable {K : Type} [Field K] {v : (PowerSeries K)ˣ} {P N : PowerSeries K}

def wr (P N : PowerSeries K) := P * euler N - N * euler P

theorem term_rule (hv : X * v.val * P = N) (h m : ℕ) (c : K) :
    N*P*(euler (localTerm v h m c) - h * localTerm v h m c) =
      wr P N * (↑((m:ℤ)-h):PowerSeries K) * localTerm v h m c := by
  apply mul_left_cancel₀ v.ne_zero
  unfold wr
  linear_combination N * P * euler_term v h m c -
    (↑((m:ℤ)-h):PowerSeries K) * localTerm v h m c * euler_quotient v hv

theorem summand_rule (hv : X * v.val * P = N) (h m n : ℕ) (c : K) :
    let a := localTerm v h m c
    let b (i : ℕ) := (↑(Ring.choose ((m:ℤ)-h) i):PowerSeries K)
    N*P*(euler (a*b n) - h * (a*b n)) =
      wr P N * ((n+1:PowerSeries K) * (a*b (n+1)) + n * (a*b n)) := by
  intro a b
  have he : (n+1:PowerSeries K)*b (n+1) =
      b n * ((↑((m:ℤ)-h):PowerSeries K)-n) := by
    simpa only [b,Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_natCast,Int.cast_one] using
      congrArg (fun i : ℤ => (i:PowerSeries K)) (binomial_step ((m:ℤ)-h) n)
  dsimp only [a,b]
  rw [euler_mul,euler_int]
  dsimp only [b] at he
  linear_combination (↑(Ring.choose ((m:ℤ)-h) n):PowerSeries K) * term_rule hv h m c -
    wr P N * localTerm v h m c * he

def part (v : (PowerSeries K)ˣ) (h M : ℕ) (c : ℕ → K) :=
  sample (range M) (fun i => localTerm v h i (c i)) (fun i => (i:ℤ)-h)

theorem part_rule (hv : X * v.val * P = N) (h M n : ℕ) (c : ℕ → K) :
    N*P*(euler (part v h M c n) - h * part v h M c n) =
      wr P N * ((n+1:PowerSeries K) * part v h M c (n+1) + n * part v h M c n) := by
  unfold part sample
  rw [euler_sum]
  simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun i _ => summand_rule hv h i n (c i)

theorem part_zero (v : (PowerSeries K)ˣ) (h M : ℕ) (c : ℕ → K) :
    part v h M c 0 = reexpand v h M c := by
  simp only [part,sample,Ring.choose_zero_right,Int.cast_one,mul_one,reexpand]

end FrameSpan
end MockCoefficients
