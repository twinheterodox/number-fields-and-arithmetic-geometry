module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Minors
open Finset Function Matrix Module
open scoped Classical

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]

theorem independent_limit (A : Matrix I I K) (h : A.det ≠ 0) (S : Submodule K (I → K))
    (s : Finset I) (hs : ∀ i ∈ s, A.row i ∈ S) : s.card ≤ finrank K S := by
  let f : s → S := fun i => ⟨A.row i,hs i i.property⟩
  have hf : LinearIndependent K f := LinearIndependent.of_comp S.subtype
    ((linearIndependent_rows_of_det_ne_zero h).comp ((↑) : s → I) Subtype.val_injective)
  simpa using hf.fintype_card_le_finrank

def mixRows (s : Finset I) (A B : Matrix I I K) : Matrix I I K :=
  Matrix.of (s.piecewise A.row B.row)

theorem mixed_det (A B : Matrix I I K) :
    (A+B).det = ∑ s : Finset I, (mixRows s A B).det :=
  detRowAlternating.map_add_univ A.row B.row

theorem mixed_scale (A B : Matrix I I K) (s : Finset I) (c : K) :
    (mixRows s A (c • B)).det = c ^ sᶜ.card * (mixRows s A B).det := by
  let d : I → K := fun i => if i ∈ sᶜ then c else 1
  have he : (mixRows s A (c • B)).row = fun i => d i • (mixRows s A B).row i := by
    funext i j
    by_cases hi : i ∈ s <;> simp [mixRows,d,hi,Matrix.row,Finset.piecewise]
  have hp : ∏ i, d i = c ^ sᶜ.card := by
    unfold d
    rw [prod_ite_mem_eq sᶜ (fun _ => c),prod_const]
  change detRowAlternating (mixRows s A (c • B)).row = _
  rw [he,AlternatingMap.map_smul_univ,hp,smul_eq_mul]
  rfl

theorem mixed_integral {A B : Matrix I I K}
    (hA : ∀ i j, IsIntegral ℤ (A i j)) (hB : ∀ i j, IsIntegral ℤ (B i j)) (s : Finset I) :
    IsIntegral ℤ (mixRows s A B).det := by
  apply IsIntegral.det
  intro i j
  by_cases hi : i ∈ s
  · simpa [mixRows,hi,Matrix.row,Finset.piecewise] using hA i j
  · simpa [mixRows,hi,Matrix.row,Finset.piecewise] using hB i j

theorem mixed_limit {A B : Matrix I I K} {s : Finset I}
    (h : (mixRows s A B).det ≠ 0) {S : Submodule K (I → K)}
    (ha : ∀ i, A.row i ∈ S) : s.card ≤ finrank K S := by
  apply independent_limit _ h S
  intro i hi
  change s.piecewise A.row B.row i ∈ S
  simpa [Finset.piecewise,hi] using ha i

end Minors
end MockCoefficients
