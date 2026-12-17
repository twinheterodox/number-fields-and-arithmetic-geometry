module

public import MockCoefficients.FrameDisplacement

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace FrameSpan
open Finset Function
open scoped Classical

open Minors Monodromy PowerSeries
variable {R : Type} [CommRing R] {q : ℕ} [NeZero q]

def shield (q : ℕ) := Q * ∏ i ∈ range q, moved q i P

def difference (q j : ℕ) := (moved q j Q * P - Q * moved q j P) *
  ∏ i ∈ (range q).erase j, moved q i P

def average (q n : ℕ) := C ((q:ℂ)⁻¹) * ∑ j ∈ range q, difference q j ^ n

theorem shield_ne (q : ℕ) [NeZero q] : shield q ≠ 0 := by
  apply mul_ne_zero Q_ne
  apply prod_ne_zero_iff.mpr
  intro j _
  apply (map_ne_zero_iff _ (rescale_injective (pow_ne_zero j (Projection.ne (NeZero.pos q))))).mpr
  exact P_ne

theorem difference_eq {ρ : R →+* ℂ} {v : (PowerSeries R)ˣ}
    (hv : X * (send ρ v).val * P = Q) {j : ℕ} (hj : j ∈ range q) :
    shield q * (chord ρ v q j - 1) = difference q j := by
  rw [shield,← mul_prod_erase _ (fun i => moved q i P) hj,difference]
  linear_combination (∏ i ∈ (range q).erase j, moved q i P) * chord_eq hv q j

theorem clear_moment {ρ : R →+* ℂ} {v : (PowerSeries R)ˣ}
    (hv : X * (send ρ v).val * P = Q) (q : ℕ) [NeZero q] (n : ℕ) :
    shield q ^ n * PowerSeries.map ρ (moment (project q) (displacement q v) n) =
      average q n := by
  rw [moment,trace_series,average,mul_left_comm,mul_sum]
  apply congrArg (_ * ·)
  apply sum_congr rfl
  intro j hj
  rw [map_pow,map_sub,map_one,← mul_pow]
  exact congrArg (· ^ n) (difference_eq hv hj)

end FrameSpan
end MockCoefficients
