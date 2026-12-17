module

public import MockCoefficients.MinorHeight
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Minors
open Finset Function Matrix Module
open scoped Classical

variable {I J K : Type} [Fintype I] [Fintype J] [Field K]

theorem pick [DecidableEq I] (M : Matrix I J K) (hM : LinearIndependent K M.row) :
    ∃ t : I → J, Injective t ∧ (M.submatrix id t).det ≠ 0 := by
  obtain ⟨T,a,ha,hs,hl⟩ := exists_linearIndependent' K M.col
  let : Fintype T := Fintype.ofInjective a ha
  have hc : Fintype.card I = Fintype.card T := by
    rw [← hM.rank_matrix,rank_eq_finrank_span_cols,← hs,
      finrank_span_eq_card hl]
  let e := Fintype.equivOfCardEq hc
  refine ⟨a ∘ e,ha.comp e.injective,?_⟩
  apply IsUnit.ne_zero
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.linearIndependent_col_iff_isUnit.mp
  exact hl.comp e e.injective

def CloseRows (M : Matrix I J K) (D q e k : ℕ) :=
  ∃ (A B : Matrix I J K) (S : Submodule K (J → K)),
    (D:K) • M = A + (q:K)^e • B ∧
    (∀ i j, IsIntegral ℤ (A i j)) ∧ (∀ i j, IsIntegral ℤ (B i j)) ∧
    (∀ i, A.row i ∈ S) ∧ finrank K S + k ≤ Fintype.card I

theorem CloseRows.select {M : Matrix I J K} {D q e k : ℕ}
    (h : CloseRows M D q e k) (t : I → J) :
    Approximated (M.submatrix id t) D q e k := by
  obtain ⟨A,B,S,hAB,hA,hB,hS,hk⟩ := h
  let L : (J → K) →ₗ[K] (I → K) := LinearMap.funLeft K K t
  refine ⟨A.submatrix id t,B.submatrix id t,S.map L,?_,fun i j => hA i (t j),
    fun i j => hB i (t j),fun i => ⟨A.row i,hS i,rfl⟩,?_⟩
  · exact congrArg (fun N : Matrix I J K => N.submatrix id t) hAB
  · exact (Nat.add_le_add_right (Submodule.finrank_map_le L S) k).trans hk

theorem lower_from_rows [NumberField K] [Nonempty I]
    {M : Matrix I J K} {X r C D q e k : ℕ} {δ U : ℝ}
    (h : CloseRows M (C * D ^ r) q e k) (hM : LinearIndependent K M.row)
    (hD : 0 < D) (hc : 0 < C) (hr : 0 < r) (hq : 0 < q)
    (hu : 0 < U) (hb : ∀ σ : K →+* ℂ, ∀ i j, ‖σ (M i j)‖ ≤ U)
    (he : Fintype.card I * (Real.log C + r * (δ * X)) + Real.log (Nat.factorial (Fintype.card I)) +
      Fintype.card I * Real.log U ≤ (e:ℝ) * k * Real.log q) : δ * X ≤ Real.log D := by
  obtain ⟨t,_,ht⟩ := pick M hM
  exact lower_from_minor (h.select t) hD hc hr hq ht hu (fun σ i j => hb σ i (t j)) he

end Minors
end MockCoefficients
