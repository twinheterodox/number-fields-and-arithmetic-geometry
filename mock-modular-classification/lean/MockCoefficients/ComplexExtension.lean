module

public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.Analysis.Complex.Cardinality
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.Algebra.MvPolynomial.Rename

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Minors
open Finset Function Matrix Module
open scoped Classical

open Cardinal IsAlgClosed

theorem map_between {K F L : Type} [Field K] [Countable K]
    [Field F] [Field L] [IsAlgClosed F] [IsAlgClosed L]
    (σ : K →+* F) (τ : K →+* L)
    (hu : ℵ₀ < #F) (he : #F = #L) :
    ∃ φ : F ≃+* L, ∀ x, φ (σ x) = τ x := by
  let := σ.toAlgebra
  let := τ.toAlgebra
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis K F
  obtain ⟨t,ht⟩ := exists_isTranscendenceBasis K L
  have hk : #K ≤ ℵ₀ := mk_le_aleph0_iff.mpr inferInstance
  have hc : #s = #t := by
    rw [← cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs hk hu,
      ← cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht hk (hu.trans_eq he),he]
  obtain ⟨e⟩ := Cardinal.eq.mp hc
  let A := Algebra.adjoin K (Set.range ((↑) : s → F))
  let B := Algebra.adjoin K (Set.range ((↑) : t → L))
  let u : A ≃ₐ[K] B :=
    hs.1.aevalEquiv.symm.trans ((MvPolynomial.renameEquiv K e).trans ht.1.aevalEquiv)
  have := isAlgClosure_of_transcendence_basis _ hs
  have := isAlgClosure_of_transcendence_basis _ ht
  refine ⟨IsAlgClosure.equivOfEquiv F L u.toRingEquiv,fun x => ?_⟩
  have hx := IsAlgClosure.equivOfEquiv_algebraMap F L u.toRingEquiv (algebraMap K A x)
  rw [AlgEquiv.coe_toRingEquiv,u.commutes] at hx
  exact hx

theorem complex_extension {K : Type} [Field K] [Countable K] (σ τ : K →+* ℂ) :
    ∃ φ : ℂ ≃+* ℂ, ∀ x, φ (σ x) = τ x :=
  map_between σ τ (by rw [mk_complex]; exact aleph0_lt_continuum) rfl

end Minors
end MockCoefficients
