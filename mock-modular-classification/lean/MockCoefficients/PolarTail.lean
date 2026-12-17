module

public import MockCoefficients.IndexedPolar

@[expose] public section
noncomputable section
namespace MockCoefficients
open Function


namespace Coordinates
open Complex Arcs
open UpperHalfPlane hiding I
open scoped Matrix MatrixGroups Modular ModularForm Classical

open Filter
open scoped Topology

def polarPart (w : ℝ) (d : ℕ) (f : ℍ → ℂ) (z : ℍ) : ℂ :=
  ∑ i ∈ Finset.range d, entry w d f i * (Periodic.qParam w z ^ i / Periodic.qParam w z ^ d)

/-- Subtract only the strictly negative powers. The constant need not vanish. -/
theorem tail_expansion {f : ℍ → ℂ} {w : ℝ} {d : ℕ} (h : Expansion w d f) (z : ℍ) :
    HasSum (fun n => entry w d f (n+d) • Periodic.qParam w z ^ n)
      ((f - polarPart w d f) z) := by
  have hs := (hasSum_nat_add_iff' d).mpr (hasSum_qExpansion h.width h.per h.hol h.bdd z)
  have hh := hs.mul_right (Periodic.qParam w z ^ d)⁻¹
  rw [sub_mul,show clear w d f z * (Periodic.qParam w z ^ d)⁻¹ = f z by
    rw [clear]
    field_simp [Periodic.qParam_ne_zero], Finset.sum_mul] at hh
  simpa only [entry,Pi.sub_apply,polarPart,smul_eq_mul,pow_add,mul_assoc,
    div_eq_mul_inv,mul_inv_cancel₀ (pow_ne_zero d (Periodic.qParam_ne_zero _)),mul_one] using hh

theorem tail_tendsto {f : ℍ → ℂ} {w : ℝ} {d : ℕ} (h : Expansion w d f) :
    Tendsto (f - polarPart w d f) atImInfty (𝓝 (entry w d f d)) := by
  simpa only [zero_add] using tendsto_atImInfty_of_hasSum_qExpansion
    (c := fun n => entry w d f (n+d)) h.width (tail_expansion h)

def frequency (w : ℚ) (d i : ℕ) := ((d:ℚ) - i) / w

theorem frequency_term (w : ℚ) (d i : ℕ) (z : ℍ) :
    exponential (frequency w d i) z =
      Periodic.qParam w z ^ i / Periodic.qParam w z ^ d := by
  rw [exponential,frequency,Periodic.qParam,← Complex.exp_nat_mul,← Complex.exp_nat_mul,
    ← Complex.exp_sub]
  congr 1
  push_cast
  ring

theorem over_expansion {K : IntermediateField ℚ ℂ} {f : ℍ → ℂ} {w : ℚ} {d : ℕ}
    (h : Expansion w d f) : Over K f ↔ ∀ i < d, entry w d f i ∈ K := by
  have hw : 0 < w := by exact_mod_cast h.width
  have hp (i) (hi : i ∈ Finset.range d) : 0 < frequency w d i :=
    div_pos (sub_pos.mpr (by exact_mod_cast Finset.mem_range.mp hi)) hw
  have hi : Set.InjOn (frequency w d) (Finset.range d) := by
    intro i _ j _ hij
    have he := (div_left_inj₀ hw.ne').mp hij
    exact_mod_cast sub_right_injective he
  have hb : IsBoundedAtImInfty (f - polarPart w d f) := (tail_tendsto h).isBigO_one ℝ
  rw [show polarPart w d f = (fun z => ∑ i ∈ Finset.range d,
    entry w d f i * exponential (frequency w d i) z) by
      funext z
      simp only [polarPart,frequency_term]] at hb
  simpa only [Finset.mem_range] using over_iff_indexed (K := K) hp hi hb

end Coordinates

end MockCoefficients
