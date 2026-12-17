module

public import MockCoefficients.TaylorRank

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Minors
open Finset Function Matrix Module
open scoped Classical

variable {K E I J : Type} [Field K] [Field E] [Fintype I] [Fintype J]

theorem mapped_rank (σ : K →+* E) (A : Matrix I J K) : A.rank ≤ (A.map σ).rank := by
  obtain ⟨T,a,ha,hs,hl⟩ := exists_linearIndependent' K A.row
  let : Fintype T := Fintype.ofInjective a ha
  let B := A.submatrix a id
  have hb : LinearIndependent K B.row := hl
  obtain ⟨t,_,ht⟩ := pick B hb
  have he : (A.map σ).submatrix a t = (B.submatrix id t).map σ := rfl
  have hu : IsUnit ((A.map σ).submatrix a t) := by
    rw [he,Matrix.isUnit_iff_isUnit_det]
    change IsUnit (σ.mapMatrix (B.submatrix id t)).det
    rw [← σ.map_det]
    exact isUnit_iff_ne_zero.mpr ((map_ne_zero σ).mpr ht)
  have hc : A.rank = Fintype.card T := by
    rw [rank_eq_finrank_span_row,← hs,finrank_span_eq_card hl]
  rw [hc,← Matrix.rank_of_isUnit _ hu]
  exact Matrix.rank_submatrix_le _ _ _

theorem dimension_transfer (σ : K →+* E) (Y : ℕ) (P : I → PowerSeries K) :
    finrank K (rowSpan Y P) ≤
      finrank E (rowSpan Y (fun i => PowerSeries.map σ (P i))) := by
  have he : (table Y P).map σ = table Y (fun i => PowerSeries.map σ (P i)) := by
    ext i n
    exact (PowerSeries.coeff_map σ _ _).symm
  have h := mapped_rank σ (table Y P)
  rw [he,rank_eq_finrank_span_row,rank_eq_finrank_span_row] at h
  exact h

end Minors
end MockCoefficients
