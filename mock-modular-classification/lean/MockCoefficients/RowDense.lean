module

public import MockCoefficients.RowGroup

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Monodromy
open Polynomial Finset Function
open scoped Classical

open Arcs Jet CongruenceSubgroup
open OAI.NumberTheory.Transcendence.MumfordTate.CForms
open scoped Matrix MatrixGroups Modular ModularForm

variable {M r : ℕ} {Γ : Subgroup Change} {A : Change → TensorIndex r → ℂ}

theorem row_density [NeZero M] (hΓ : Gamma M ≤ Γ) {f : Row → ℂ} (hf : Regular f)
    (he : ∀ g ∈ Γ, f (bottom g) = 0) (v : Row) : f v = 0 := by
  have hl (j : ℕ) : f (samples M (j+1),v.2) = 0 := by
    let x := samples M (j+1)
    have hx : x ≠ 0 := by
      unfold x samples
      exact mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne M))
        (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j))
    obtain ⟨p,hp⟩ := hf.curve (C x) X
    have hi : Injective (fun k => 1 + samples M k * x) := by
      intro k l h
      exact distinct_samples M (mul_right_cancel₀ hx (add_left_cancel h))
    have hp0 : p = 0 := by
      apply zero_on_sequence _ hi
      intro k
      have h := he _ (Γ.mul_mem (hΓ (down_mem M (j+1))) (hΓ (up_mem M k)))
      have e : bottom (down M (j+1)) = (x,1) := by simp [bottom,down,x,samples]
      rw [bottom_mul,act_up,e] at h
      rw [hp,eval_C,eval_X]
      exact h
    have e := hp v.2
    rw [eval_C,eval_X,hp0,eval_zero] at e
    exact e.symm
  obtain ⟨p,hp⟩ := hf.curve X (C v.2)
  have h0 : p = 0 := by
    apply zero_on_sequence _ ((distinct_samples M).comp Nat.succ_injective)
    intro j
    rw [hp,eval_C,eval_X]
    exact hl j
  simpa [h0] using (hp v.1).symm

def track (Γ : Subgroup Change) (A : Change → TensorIndex r → ℂ) : Set (Row × ℂ) :=
  {p | ∃ g ∈ Γ, p = (bottom g,A g (fun _ => 1))}

theorem dense_track [NeZero M] (hΓ : Gamma M ≤ Γ) : DenseRows (track Γ A) := by
  intro f hf he
  exact row_density hΓ hf (fun g hg => he _ _ ⟨g,hg,rfl⟩)

end Monodromy
end MockCoefficients
