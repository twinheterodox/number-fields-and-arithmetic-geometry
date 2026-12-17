module

public import MockCoefficients.PolarWitness

@[expose] public section
noncomputable section
namespace MockCoefficients
open Function


namespace Coordinates
open Complex Arcs
open UpperHalfPlane hiding I
open scoped Matrix MatrixGroups Modular ModularForm Classical

open Filter
variable {K : IntermediateField ℚ ℂ} {F : ℍ → ℂ}

/-- Algebraicity modulo bounded remainders is exactly the condition on each
coefficient, even if the available expression used unrelated frequencies. -/
theorem over_iff_coefficients {s : Finset ℚ} {c : ℚ → ℂ} (hs : ∀ t ∈ s, 0 < t)
    (hb : IsBoundedAtImInfty (F - principalSum s c)) :
    Over K F ↔ ∀ r ∈ s, c r ∈ K := by
  constructor
  · intro h r hr
    obtain ⟨t,ht,hex⟩ := h.expand
    obtain ⟨b,hbK,hb'⟩ := hex (s ∪ t) Finset.subset_union_right
    let a : ℚ → ℂ := fun u => if u ∈ s then c u else 0
    have he : principalSum (s ∪ t) a = principalSum s c := by
      funext z
      unfold principalSum
      rw [← Finset.sum_subset (f := fun u => a u * exponential u z)
        (Finset.subset_union_left (s₁ := s) (s₂ := t)) (fun u _ hu => by simp [a,hu])]
      exact Finset.sum_congr rfl (fun u hu => by simp [a,hu])
    have he' : principalSum (s ∪ t) (a - b) =
        (F - principalSum (s ∪ t) b) + (-1:ℂ) • (F - principalSum s c) := by
      rw [← he,neg_one_smul]
      funext z
      simp only [principalSum,Pi.sub_apply,Pi.add_apply,Pi.neg_apply,sub_mul,
        Finset.sum_sub_distrib]
      abel
    have hb'' : IsBoundedAtImInfty (principalSum (s ∪ t) (a - b)) := by
      rw [he']
      exact BoundedAtFilter.add hb' (BoundedAtFilter.smul (-1:ℂ) hb)
    have h₀ := principalSum_zero (fun u hu => (Finset.mem_union.mp hu).elim (hs u) (ht u))
      hb'' r (Finset.mem_union_left _ hr)
    have h₁ : c r = b r := by simpa [a,hr,sub_eq_zero] using h₀
    rw [h₁]
    exact hbK r
  · intro hc
    have hp : Over K (principalSum s c) := by
      rw [show principalSum s c = ∑ r ∈ s.attach, c r • exponential r by
        funext z
        simp only [principalSum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
        exact (Finset.sum_attach s (fun r => c r * exponential r z)).symm]
      exact .sum _ (fun r => .smul (hc r r.property) (.term (hs r r.property)))
    simpa only [sub_add_cancel] using Over.add (Over.bounded hb) hp

end Coordinates

end MockCoefficients
