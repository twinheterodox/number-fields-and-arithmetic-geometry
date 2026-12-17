module

public import MockCoefficients.WeakOrbit

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Arithmetic

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve
open UpperHalfPlane ModularForm CongruenceSubgroup MatrixGroups LaurentSeries
open scoped Classical ModularForm
variable {N : ℕ} [NeZero N] {k : ℤ} {f g : ℍ → ℂ}

open Module

theorem Essential.combination {ι : Type} {v : ι → ℍ → ℂ}
    (hs : ∀ i, Essential N k (v i)) (c : ι → ℂ) (s : Finset ι) :
    Essential N k (∑ i ∈ s, c i • v i) ∧
      rows N (∑ i ∈ s, c i • v i) = ∑ i ∈ s, c i • rows N (v i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty]
    exact ⟨Essential.zero N k,row_zero N⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    have h := (hs i).smul (c i)
    refine ⟨h.add ih.1,?_⟩
    rw [row_add h.weak ih.1.weak,row_smul (hs i).weak,ih.2]

/-- A finite independent family spanning the input, with zero constant
and algebraic Laurent coefficients simultaneously at all cusps. -/
theorem Essential.algebraic_family (hf : Essential N k f) :
    ∃ (m : ℕ) (v : Fin m → ℍ → ℂ) (c : Fin m → ℂ),
      (∀ i, Essential N k (v i)) ∧ LinearIndependent ℂ v ∧
      (∀ i (γ : SL(2, ℤ)) n, rows N (v i ∣[k] γ) n ∈ algs) ∧
      ∑ i, c i • v i = f := by
  let V := orbitSpace algs (rows N f)
  let : FiniteDimensional ℂ V := hf.finite
  obtain ⟨b,hb⟩ := fixed_basis algs (rows N f)
  choose v hv hr using fun i => hf.realize (b i).property
  let x : V := ⟨_,self_mem algs (rows N f)⟩
  refine ⟨_,v,fun j => b.repr x j,hv,?_,?_,?_⟩
  · apply Fintype.linearIndependent_iff.mpr
    intro a ha
    apply Fintype.linearIndependent_iff.mp b.linearIndependent a
    apply V.subtype_injective
    have he := (Essential.combination hv a Finset.univ).2
    rw [ha,row_zero] at he
    rw [map_sum,map_zero]
    simpa only [hr,map_smul,Submodule.subtype_apply] using he.symm
  · intro i
    exact (hv i).all_algebraic (by rw [hr]; exact hb i)
  · obtain ⟨hs,he⟩ := Essential.combination hv (fun i => b.repr x i) Finset.univ
    apply row_ext hs.weak hf.weak
    rw [he]
    have h := congrArg V.subtype (b.sum_repr x)
    rw [map_sum] at h
    simpa only [hr,map_smul,Submodule.subtype_apply] using h

end Arithmetic
end MockCoefficients
