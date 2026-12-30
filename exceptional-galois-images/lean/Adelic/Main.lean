module

public import Adelic.Families

@[expose] public section
noncomputable section
namespace Adelic

/-- The two product assertions with identical integer set and cutoff.
Both maps specialize the unique arithmetic extension on each factor. -/
theorem exceptional_families (Y : Families) :
    ∃ (L : ℕ) (h : Y.start ≤ L) (a : Actions (Y.models L h)),
      (∀ a' : Actions (Y.models L h), ∀ v, (a' v).f = (a v).f) ∧
      ∃ (X : Set ℕ) (Z : Set ℚ), (∀ n ∈ X, 1 < n) ∧ (∀ x ∈ Z, x ≠ 0 ∧ x ≠ 1) ∧
        (∀ z : ℤ, (z : ℚ) ∈ Z ↔ ∃ n ∈ X, z = (n : ℤ)) ∧
        Estimate 1 (natMiss X) ∧ Estimate 2 (ratMiss Z) ∧
        Function.Surjective (fun σ : GQ => fun n : X => fun v : Above L =>
          (a v).f ((Y.models L h v).point (n.val : ℚ) σ)) ∧
        Function.Surjective (fun σ : GQ => fun x : Z => fun v : Above L =>
          (a v).f ((Y.models L h v).point x.val σ)) := by
  obtain ⟨m,hm⟩ := uniform_spread Y.b
  let L := Y.start + m + 2 + Y.R^2 + inertiaPower (Nat.card Y.K) Y.D*(2*halfWidth)
  have hs : Spanning Y.b L := fun v => hm v.val (by have := v.property; unfold L at *; omega)
  have h : Y.start ≤ L := by unfold L; omega
  obtain ⟨a⟩ := actions_exist (Y.models L h) hs
  exact ⟨L,h,a,fun a' v => action_unique _ (a' v) (a v),
    Y.result h (by unfold L; omega) (by unfold L; omega) (by unfold L; omega) hs a⟩

end Adelic
