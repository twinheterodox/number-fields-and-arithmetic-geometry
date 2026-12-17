module

public import MockCoefficients.FrameApproximation
public import MockCoefficients.TaylorGeometry

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace FrameSpan
open Finset Function
open scoped Classical

open Minors Monodromy PowerSeries
variable {K : Type} [Field K] {w r m d q L X N D : ℕ}
variable {v : (PowerSeries (IntegralPart K))ˣ} {f : PowerSeries K}
variable {c : ℕ → IntegralPart K}

def witness (σ : K →+* ℂ) (hw : w ≠ 0) (r m d q L N D : ℕ)
    (v : (PowerSeries (IntegralPart K))ˣ) (f : PowerSeries K)
    (i : Window r m × Fin (L+1)) :=
  ((D:ℂ)^(4*m-heightIndex i.1)) •
    (PowerSeries.map σ (auxFactors K hw baseIndex slopeIndex heightIndex (r*(4*m)) d (4*m) L i) *
      totalCut (corrected (embed σ) v (2*d) q (scaled σ D f)) (heightIndex i.1) N)

theorem map_scale (σ : K →+* ℂ) (x : K) (g : PowerSeries K) :
    PowerSeries.map σ (x • g) = σ x • PowerSeries.map σ g := by
  ext n
  rw [coeff_map,map_smul,smul_eq_mul,map_mul,map_smul,smul_eq_mul,coeff_map]

theorem witness_cut (σ : K →+* ℂ) (hw : w ≠ 0)
    (hc : ∀ n ≤ X+d, forgetIntegral K (coeff n (reexpand v (2*d) (X+d+1) c)) =
      (D:K) * coeff n (PowerSeries.expand 2 (NeZero.ne 2) f))
    (i : Window r m × Fin (L+1)) :
    cut (X+d) (PowerSeries.map σ (localRows hw baseIndex slopeIndex heightIndex
      (r*(4*m)) d (4*m) L X q N D v c i)) =
      cut (X+d) (witness σ hw r m d q L N D v f i) := by
  rw [localRows,witness,map_scale,map_pow,map_natCast,map_mul]
  exact cut_scale_mul _ _ (agree_approximant σ hc q _ _)

theorem witness_span (σ : K →+* ℂ) (hw : w ≠ 0)
    (hc : ∀ n ≤ X+d, forgetIntegral K (coeff n (reexpand v (2*d) (X+d+1) c)) =
      (D:K) * coeff n (PowerSeries.expand 2 (NeZero.ne 2) f)) :
    rowSpan (X+d) (fun i => PowerSeries.map σ
      (localRows hw (baseIndex (r := r) (m := m)) slopeIndex heightIndex
        (r*(4*m)) d (4*m) L X q N D v c i)) =
      rowSpan (X+d) (witness σ hw r m d q L N D v f) := by
  unfold rowSpan
  congr 2
  exact funext (witness_cut σ hw hc)

end FrameSpan
end MockCoefficients
