module

public import Endoscopy.Family
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section
noncomputable section
namespace Endoscopy.Arithmetic

/-- Class field, root datum and automorphic inputs, for a fixed
surjection on the nonic ray group for each admissible q. -/
structure Realization (a : Arithmetic) where
  ray : ∀ q, a.base q → a.powers q 19 → Ray q
  spectrum : ∀ q h u, (ray q h u).Spectrum
  variation : ∀ q l, ∀ [Fact (Nat.Prime l)], a.usePrime q l →
    ∀ h u, Ray.Variation (spectrum q h u) l

def Realization.Result {a : Arithmetic} (v : a.Realization) (q : ℕ) : Prop :=
  ∃ h u, (v.ray q h u).Image ∧ (v.spectrum q h u).Matches

theorem Realization.atPrime {a : Arithmetic} (v : a.Realization)
    {q l : ℕ} (h : a.usePrime q l) : v.Result q := by
  obtain ⟨b,u,hm,hl⟩ := a.input h
  have : Fact (Nat.Prime l) := ⟨by rcases hl with rfl|rfl <;> norm_num⟩
  exact ⟨b,u,(v.ray q b u).image,Ray.allPrimes (v.variation q l h b u) hm⟩

end Endoscopy.Arithmetic
