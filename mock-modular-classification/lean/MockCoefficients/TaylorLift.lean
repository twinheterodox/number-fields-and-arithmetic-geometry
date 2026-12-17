module

public import MockCoefficients.TaylorCut
public import MockCoefficients.MinorReindex

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Minors
open Finset Function Matrix Module
open scoped Classical

open PowerSeries
variable {K : Type} [Field K] {Y D q : ℕ} {f : PowerSeries K}

abbrev IntegralPart (K : Type) [Field K] := integralClosure ℤ K

def forgetIntegral (K : Type) [Field K] : IntegralPart K →+* K :=
  (integralClosure ℤ K).val.toRingHom

theorem lift_series (hf : Cleared Y D f) :
    ∃ g : PowerSeries (IntegralPart K), ∀ n ≤ Y,
      forgetIntegral K (coeff n g) = (D:K) * coeff n f := by
  let b (n : ℕ) : IntegralPart K := if hn : n ≤ Y then ⟨_,hf n hn⟩ else 0
  refine ⟨PowerSeries.mk b,fun n hn => ?_⟩
  rw [coeff_mk,show b n = ⟨_,hf n hn⟩ from dite_eq_left hn]
  rfl

theorem forget_cleared (g : PowerSeries (IntegralPart K)) (Y : ℕ) :
    Cleared Y 1 (PowerSeries.map (forgetIntegral K) g) := by
  intro n _
  rw [Nat.cast_one,one_mul,coeff_map]
  exact (coeff n g).property

theorem lift_removed {g : PowerSeries (IntegralPart K)}
    (hg : ∀ n ≤ Y, forgetIntegral K (coeff n g) = (D:K) * coeff n f) (d q : ℕ) :
    ∀ n < Y+1, coeff n (PowerSeries.map (forgetIntegral K) (removed q d g)) =
      coeff n ((D:K) • removed q d f) := by
  intro n hn
  rw [coeff_map,map_smul,smul_eq_mul,removed_coeff,removed_coeff]
  split
  · rw [map_zero,mul_zero]
  · exact hg _ (Nat.le_of_lt_succ hn)

theorem lift_power {g : PowerSeries (IntegralPart K)}
    (hg : ∀ n ≤ Y, forgetIntegral K (coeff n g) = (D:K) * coeff n f) (d q j : ℕ) :
    ∀ n < Y+1, coeff n (PowerSeries.map (forgetIntegral K) ((removed q d g)^j)) =
      coeff n (((D:K)^j) • (removed q d f)^j) := by
  rw [map_pow,← smul_pow]
  exact same_power (lift_removed hg d q) j

end Minors
end MockCoefficients
