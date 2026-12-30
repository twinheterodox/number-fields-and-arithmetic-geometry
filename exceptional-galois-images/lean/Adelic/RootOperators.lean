module

public import Adelic.Monodromy

@[expose] public section
noncomputable section
namespace Adelic
open Polynomial

variable {p : ℕ} [Fact p.Prime] {I H F : Type} [Group H] [Group F] [TopologicalSpace H]
  {r : H →* F}

abbrev LieSpace (p : ℕ) (I : Type) := I → ZMod p

/-- Root coordinates for the adjoint representation. Simplicity here is
Lie simplicity in the generating root directions, before passing to
the rational point group. -/
structure RootOperators (U : Layers r p (LieSpace p I)) where
  Root : Type
  sub : Root → ZMod p → F
  bracket : Root → Module.End (ZMod p) (LieSpace p I)
  action : ∀ a x (f : LieSpace p I →ₗ[ZMod p] ZMod p),
    ∃ P : (ZMod p)[X], P.natDegree < p ∧ P.coeff 1 = f (bracket a x) ∧
      ∀ t, P.eval t = f (U.act (sub a t) x)
  simple : ∀ W : Submodule (ZMod p) (LieSpace p I),
    (∀ a x, x ∈ W → bracket a x ∈ W) → W = ⊥ ∨ W = ⊤

variable {U : Layers r p (LieSpace p I)}

theorem RootOperators.irreducible (X : RootOperators U) : U.Irreducible := by
  intro W h
  apply X.simple
  intro a x hx
  by_contra hn
  obtain ⟨f,hf,hw⟩ := Submodule.exists_le_ker_of_notMem hn
  obtain ⟨P,hd,hc,he⟩ := X.action a x f
  have hz : P = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero P (Function.injective_id)
    · intro t
      rw [he]
      exact hw (h _ x hx)
    · rwa [ZMod.card]
  rw [hz,coeff_zero] at hc
  exact hf hc.symm

/-- Jet and nilpotence of a Chevalley root element at parameter 1. -/
structure RootLift (U : Layers r p (LieSpace p I)) where
  x : H
  power : x^p ∈ U.K 0
  nonzero : U.jet 0 (x^p) ≠ 0
  nilpotent : ∃ d : ℕ, d < p ∧ (U.act (r x) - 1)^d = 0

theorem RootLift.test (x : RootLift U) (X : RootOperators U) : LayerTest r p :=
  ⟨_,_,_,U,X.irreducible,x.x,x.power,x.nonzero,x.nilpotent⟩

end Adelic
