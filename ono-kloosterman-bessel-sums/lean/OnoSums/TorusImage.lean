module

public import OnoSums.AxisRatio

@[expose] public section
noncomputable section
namespace OnoSums

variable {Γ : Type} [Group Γ]

/-- Zariski closedness on the multiplicative group. -/
def closedImage (q : Γ →* ℂˣ) : Prop :=
  ∀ x : ℂˣ, (∀ P : Polynomial ℂ, (∀ g, P.eval (q g : ℂ) = 0) →
    P.eval (x:ℂ) = 0) → x ∈ Set.range q

theorem full_image {q : Γ →* ℂˣ} (hc : closedImage q)
    (hi : (Set.range q).Infinite) : Function.Surjective q := by
  intro x
  apply hc
  intro P hz
  have he : P = 0 := by
    apply P.eq_zero_of_infinite_isRoot
    refine (hi.image (f := fun a : ℂˣ => (a:ℂ)) Units.val_injective.injOn).mono ?_
    rintro _ ⟨_,⟨g,rfl⟩,rfl⟩
    exact hz g
  simp [he]

/-- The weight input for trace-zero endomorphisms on restriction to
the field of a finite extension. The last condition is the weight of
the trivial representation, which applies if the projective image
is finite. -/
structure TorusComparison (m : Γ → Mat 2) where
  k : ℕ
  lower : 2 ≤ k
  ht : Set ℤ
  spectrum : ht = adjointWeights k
  closed : ∀ q, matchesAxis m q → closedImage q
  finite : ∀ q, matchesAxis m q → (Set.range q).Finite → ht = {0}

theorem torus_surjective {m : Γ → Mat 2} (h : TorusComparison m)
    {q : Γ →* ℂˣ} (hq : matchesAxis m q) : Function.Surjective q := by
  apply full_image (h.closed q hq)
  intro hf
  have hw : (h.k : ℤ) - 1 ∈ h.ht := by rw [h.spectrum]; simp [adjointWeights]
  rw [h.finite _ hq hf,Set.mem_singleton_iff] at hw
  have := h.lower
  omega

end OnoSums
