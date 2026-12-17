module

public import MockCoefficients.Divisibility
public import Mathlib.Analysis.PSeries

@[expose] public section
noncomputable section
namespace MockCoefficients
open Finset Function


namespace Density
open scoped Classical

theorem Thin.union {U V : Set ℕ} (hu : Thin U) (hv : Thin V) : Thin (U ∪ V) := by
  unfold Thin at *
  refine Summable.of_nonneg_of_le (fun d => Set.indicator_nonneg (fun i _ => by positivity) d)
    (fun d => ?_) (hu.add hv)
  simp only [Set.indicator, Set.mem_union]
  split_ifs <;> first | positivity | simp_all

theorem thin_finset (s : Finset ℕ) : Thin (↑s : Set ℕ) :=
  summable_of_ne_finset_zero (s := s) fun _ h => Set.indicator_of_notMem h _

/-- The divisibility tests for powers with exponent at least two have
summable reciprocal mass, even if the bases include composite numbers. -/
def powers : Set ℕ := Set.range fun z : ℕ × ℕ => (z.1 + 2) ^ (z.2 + 2)

theorem powers_pos (d : ℕ) (h : d ∈ powers) : 0 < d := by
  obtain ⟨z,rfl⟩ := h
  positivity

theorem thin_powers : Thin powers := by
  let D (z : ℕ × ℕ) := (z.1+2) ^ (z.2+2)
  have hs : Summable (fun z => (1:ℝ) / (D z)) := by
    have hp := (summable_nat_add_iff 2).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2:ℕ)))
    have hg := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    have hprod : Summable (fun z : ℕ × ℕ => ((1:ℝ)/2)^z.2 * (1 / (↑(z.1+2 : ℕ) : ℝ)^2)) := by
      refine (summable_prod_of_nonneg ?_).mpr ?_
      · intro z
        simp only [Pi.zero_apply]
        positivity
      refine ⟨fun i => hg.mul_right (1 / (↑(i+2 : ℕ) : ℝ)^2),?_⟩
      simp only [tsum_mul_right]
      exact hp.mul_left _
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun z => ?_) hprod
    simp only [D,pow_add]
    rw [one_div_pow, ← mul_div_mul_comm, one_mul]
    gcongr
    norm_cast
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
  change Thin (Set.range D)
  apply summable_subtype_iff_indicator.mp
  exact (hs.comp_injective (Set.rangeSplitting_injective D)).congr fun z => by
    simp only [comp_apply,Set.apply_rangeSplitting]

end Density

end MockCoefficients
