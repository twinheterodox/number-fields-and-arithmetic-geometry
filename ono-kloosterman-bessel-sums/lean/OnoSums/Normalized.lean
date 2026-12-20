module

public import OnoSums.Lists

@[expose] public section
noncomputable section
namespace OnoSums
open IntermediateField

variable {I : Type}

/-- Coordinates used for the linear vanishing and rank tests. -/
def normalized (x : I → ℂ) (o : Option I) := o.elim (1/tau) (fun i => x i / tau)

theorem normalized_field (x : I → ℂ) : gen (normalized x) = gen (plusPi x) := by
  rw [gen_option]
  apply le_antisymm
  · apply gen_le.mpr
    obtain ⟨hle,ht⟩ := withPi_le.mp (le_refl (withPi (gen x)))
    rintro (_|i)
    · exact (withPi (gen x)).div_mem (IntermediateField.one_mem _) ht
    · exact (withPi (gen x)).div_mem (hle (in_gen x i)) ht
  · have ht : tau ∈ gen (normalized x) := by
      have hn : 1 / tau ∈ gen (normalized x) := in_gen _ none
      simpa using (gen (normalized x)).inv_mem hn
    refine withPi_le.mpr ⟨gen_le.mpr fun i => ?_,ht⟩
    have hi : x i / tau ∈ gen (normalized x) := in_gen _ (some i)
    simpa only [div_mul_cancel₀ _ tau_ne] using (gen (normalized x)).mul_mem hi ht

theorem independent_normalized [Fintype I] {x : I → ℂ}
    (h : AlgebraicIndependent A (plusPi x)) : AlgebraicIndependent A (normalized x) := by
  apply full_degree
  rw [normalized_field,exact_degree h]

end OnoSums
