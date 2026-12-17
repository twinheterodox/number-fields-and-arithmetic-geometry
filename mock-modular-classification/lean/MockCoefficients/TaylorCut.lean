module

public import MockCoefficients.TaylorReexpand

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Minors
open Finset Function
open scoped Classical

open PowerSeries
variable {R : Type} [CommRing R] {q M : ℕ} {f g : PowerSeries R}

theorem same_power (h : ∀ n < M, coeff n f = coeff n g) (j : ℕ) :
    ∀ n < M, coeff n (f^j) = coeff n (g^j) := by
  have hd : X^M ∣ f-g := by
    refine X_pow_dvd_iff.mpr (fun n hn => ?_)
    rw [map_sub,h n hn,sub_self]
  intro n hn
  have hp := X_pow_dvd_iff.mp (hd.trans ((Commute.all f g).sub_dvd_pow_sub_pow j)) n hn
  rwa [map_sub,sub_eq_zero] at hp

theorem same_removed (h : ∀ n < M, coeff n f = coeff n g) (d q : ℕ) :
    ∀ n < M, coeff n (removed q d f) = coeff n (removed q d g) := by
  intro n hn
  rw [removed_coeff,removed_coeff,h n hn]

theorem integral_approximation (hq : q.Prime) {v : (PowerSeries R)ˣ}
    (hv : constantCoeff v.val = 1) (f : PowerSeries R) (h M : ℕ) :
    ∃ c, (∀ n < M, coeff n (reexpand v h M c) = coeff n f) ∧
      ∀ j e N : ℕ, q*(e+j) ≤ N+1 → ∃ B : PowerSeries R, ∀ n < M,
        coeff n ((removed q h f)^j - totalCut (localCorrection v h M q c) j N) =
          (q:R)^e * coeff n B := by
  obtain ⟨c,hc,hs⟩ := finite_approximation hq hv f h M
  refine ⟨c,hc,fun j e N hn => ?_⟩
  obtain ⟨B,hB⟩ := hs j e N hn
  refine ⟨B,fun n h => ?_⟩
  rw [map_sub,← same_power (same_removed hc _ _) j n h,← map_sub,hB,
    ← map_natCast (C (R := R)) q,← map_pow,coeff_C_mul]

end Minors
end MockCoefficients
