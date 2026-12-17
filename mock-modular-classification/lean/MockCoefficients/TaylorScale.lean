module

public import MockCoefficients.TaylorLift
public import MockCoefficients.TaylorPrimitive

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Minors
open Finset Function Matrix Module
open scoped Classical

open PowerSeries Arithmetic Jet Monodromy
variable {K : Type} [Field K] {Y q D w d m X : ℕ} {a : ℕ → ℂ} {f : PowerSeries K}
variable {v : (PowerSeries (IntegralPart K))ˣ}

def approximant (v : (PowerSeries (IntegralPart K))ˣ) (d Y q : ℕ)
    (c : ℕ → IntegralPart K) (j N : ℕ) : PowerSeries K :=
  PowerSeries.map (forgetIntegral K) (totalCut (localCorrection v d (Y+1) q c) j N)

theorem scaled_approximation (hq : q.Prime) (hv : constantCoeff v.val = 1)
    (hf : Cleared Y D f) (d : ℕ) :
    ∃ c, (∀ n ≤ Y, forgetIntegral K (coeff n (reexpand v d (Y+1) c)) =
      (D:K) * coeff n f) ∧
      ∀ j e N : ℕ, q*(e+j) ≤ N+1 → ∃ B : PowerSeries K, Cleared Y 1 B ∧
        ∀ n ≤ Y, coeff n (((D:K)^j) • (removed q d f)^j - approximant v d Y q c j N) =
          (q:K)^e * coeff n B := by
  obtain ⟨g,hg⟩ := lift_series hf
  obtain ⟨c,hc,hs⟩ := integral_approximation hq hv g d (Y+1)
  refine ⟨c,fun n hn => ?_,?_⟩
  · rw [hc n (Nat.lt_succ_of_le hn),hg n hn]
  intro j e N hn
  obtain ⟨B,hB⟩ := hs j e N hn
  refine ⟨PowerSeries.map (forgetIntegral K) B,forget_cleared B _,fun n h => ?_⟩
  have hl := Nat.lt_succ_of_le h
  rw [map_sub,← lift_power hg d q j n hl,approximant,← map_sub,← map_sub,coeff_map,hB n hl,
    map_mul,map_pow,map_natCast,coeff_map]

theorem initial_approximation [NumberField K] (hq : q.Prime) (ho : q.Coprime 2)
    (hv : constantCoeff v.val = 1) (σ : K →+* ℂ)
    (hf : ∀ n, σ (coeff n f) = inverseBolCoeff w d 0 a n)
    (h : Denom.ClearsFull (integralNeg w d a) (integralPos w d a) X D) :
    ∃ c, (∀ n ≤ X+d, forgetIntegral K (coeff n (reexpand v (2*d) (X+d+1) c)) =
      (D:K) * coeff n (PowerSeries.expand 2 (NeZero.ne 2) f)) ∧
      ∀ j e N : ℕ, q*(e+j) ≤ N+1 → ∃ B : PowerSeries K, Cleared (X+d) 1 B ∧
        ∀ n ≤ X+d, coeff n (((D:K)^j) • (PowerSeries.expand 2 (NeZero.ne 2) (removed q d f))^j -
          approximant v (2*d) (X+d) q c j N) = (q:K)^e * coeff n B := by
  have he := scaled_approximation hq hv ((cleared_initial σ hf h).reindex (NeZero.ne 2)) (2*d)
  rwa [remove_reindex f d ho] at he

end Minors
end MockCoefficients
