module

public import MockCoefficients.TaylorRows
public import MockCoefficients.TaylorEmbedding

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Minors
open Finset Function Matrix Module
open scoped Classical

open PowerSeries Arithmetic Jet Monodromy
variable {K ι : Type} [Field K] [Fintype ι] {w d m q X : ℕ} {a : ℕ → ℂ} {f : PowerSeries K}
variable {v : (PowerSeries (IntegralPart K))ˣ}

/-- The remaining dimension bound is a statement about complex coefficients. -/
def small_span (σ : K →+* ℂ) (hw : w ≠ 0) (b l j : ι → ℕ) (s d m L X q N k : ℕ)
    (v : (PowerSeries (IntegralPart K))ˣ) (f : PowerSeries K) :=
  ∀ (D : ℕ) (c : ℕ → IntegralPart K),
    (∀ n ≤ X+d, forgetIntegral K (coeff n (reexpand v (2*d) (X+d+1) c)) =
      (D:K) * coeff n (PowerSeries.expand 2 (NeZero.ne 2) f)) →
    finrank ℂ (rowSpan (X+d) (fun i => PowerSeries.map σ
      (localRows hw b l j s d m L X q N D v c i))) + k ≤ Fintype.card (ι × Fin (L+1))

theorem estimates_of_span [NumberField K] (hq : q.Prime) (ho : q.Coprime 2)
    (hv : constantCoeff v.val = 1) (σ : K →+* ℂ)
    (hf : ∀ n, σ (coeff n f) = inverseBolCoeff w d 0 a n)
    (hw : w ≠ 0) (b l j : ι → ℕ) (hj : ∀ i, j i ≤ m) (s L : ℕ)
    {e N k : ℕ} (hn : q*(e+m) ≤ N+1)
    {μ γ α : ℝ} (hl : (L:ℝ) ≤ μ * X + γ)
    (he : Fintype.card (ι × Fin (L+1)) * (α * X) ≤ (e:ℝ) * k * Real.log q)
    (hcut : LinearIndependent K (table (X+d) (auxRows hw b l j s d m L (removed q d f))).row)
    (hr : small_span σ hw b l j s d m L X q N k v f) :
    Estimates hw b l j s d m q X (removed q d f) a μ γ α := by
  have hdim := hcut.fintype_card_le_finrank
  rw [Module.finrank_pi,Fintype.card_fin] at hdim
  refine ⟨L,e,k,hl,hdim,he,hcut,fun D hD => ?_⟩
  apply approximation_of_rank hq ho hv σ hf hw b l j hj s L hn hD
  intro c hc
  exact (Nat.add_le_add_right (dimension_transfer σ _ _) k).trans (hr D c hc)

end Minors
end MockCoefficients
