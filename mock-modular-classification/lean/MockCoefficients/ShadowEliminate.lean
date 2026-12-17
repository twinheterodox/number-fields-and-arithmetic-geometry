module

public import MockCoefficients.ShadowStep

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Eigenforms
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight
open Finset Filter UpperHalfPlane
open scoped Classical ComplexConjugate ModularForm Modular
variable {r M N : ℕ}

open Arithmetic Jet Coordinates Arcs
variable {p d : ℕ} {s t : Weight.Newform r} {f g : ℍ → ℂ} {u : ℕ → ℂ}

def oldFamily (S : Finset (Weight.Newform r)) : Submodule ℂ (ℍ → ℂ) :=
  Submodule.span ℂ {g | ∃ t ∈ S, ∃ d : ℕ, 0 < d ∧ g = oldAt d t}

variable {S : Finset (Weight.Newform r)}

theorem oldFamily_mem (ht : t ∈ S) (hd : 0 < d) : oldAt d t ∈ oldFamily S :=
  Submodule.subset_span ⟨t,ht,d,hd,rfl⟩

theorem oldFamily_empty (h : g ∈ oldFamily (∅ : Finset (Weight.Newform r))) : g = 0 := by
  simpa [oldFamily] using h

theorem reduceAt_span (h : g ∈ oldFamily (insert s S)) :
    ∀ᶠ p : ℕ in atTop, ∀ [NeZero p], p.Prime → s.a p = 0 → reduceAt s p g ∈ oldFamily S := by
  unfold oldFamily at h
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨t,ht,d,hd,rfl⟩ := hy
    filter_upwards [eventually_gt_atTop d] with p hgt
    intro _ hp ha
    have hc : p.Coprime d :=
      hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hd hgt)
    rcases Finset.mem_insert.mp ht with rfl|ht
    · rw [reduceAt_zero _ hp ha hd hc]
      exact (oldFamily S).zero_mem
    rw [reduceAt_old s t hp hd hc]
    have h₁ := oldFamily_mem ht (mul_pos hd hp.pos)
    have h₂ := oldFamily_mem ht (mul_pos hd (pow_pos hp.pos 2))
    exact (oldFamily S).add_mem ((oldFamily S).sub_mem ((oldFamily S).smul_mem _ h₁)
      ((oldFamily S).smul_mem _ h₂)) ((oldFamily S).smul_mem _ h₂)
  | zero =>
    refine .of_forall fun p _ _ _ => ?_
    have hz := reduceAt_smul s p 0 (0 : ℍ → ℂ)
    simp only [zero_smul] at hz
    rw [hz]
    exact (oldFamily S).zero_mem
  | add x y _ _ ih jh =>
    filter_upwards [ih,jh] with p hi hj
    intro _ hp ha
    rw [reduceAt_add]
    exact (oldFamily S).add_mem (hi hp ha) (hj hp ha)
  | smul c y _ ih =>
    filter_upwards [ih] with p hi
    intro _ hp ha
    rw [reduceAt_smul]
    exact (oldFamily S).smul_mem _ (hi hp ha)

end Eigenforms
end MockCoefficients
