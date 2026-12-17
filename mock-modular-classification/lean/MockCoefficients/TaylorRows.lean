module

public import MockCoefficients.TaylorRank
public import MockCoefficients.TaylorRow

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Minors
open Finset Function Matrix Module
open scoped Classical

open PowerSeries Arithmetic Jet Monodromy
variable {K ι : Type} [Field K] [Fintype ι] {w d m q X : ℕ} {a : ℕ → ℂ} {f : PowerSeries K}
variable {v : (PowerSeries (IntegralPart K))ˣ}

def localRows (hw : w ≠ 0) (b l j : ι → ℕ) (s d m L X q N D : ℕ)
    (v : (PowerSeries (IntegralPart K))ˣ) (c : ℕ → IntegralPart K)
    (i : ι × Fin (L+1)) :=
  ((D:K)^(m-j i.1)) • (auxFactors K hw b l j s d m L i *
    approximant v (2*d) (X+d) q c (j i.1) N)

theorem approximation_of_rank [NumberField K] (hq : q.Prime) (ho : q.Coprime 2)
    (hv : constantCoeff v.val = 1) (σ : K →+* ℂ)
    (hf : ∀ n, σ (coeff n f) = inverseBolCoeff w d 0 a n)
    (hw : w ≠ 0) (b l j : ι → ℕ) (hj : ∀ i, j i ≤ m) (s L : ℕ)
    {e N k D : ℕ} (hn : q*(e+m) ≤ N+1)
    (h : Denom.ClearsFull (integralNeg w d a) (integralPos w d a) X D)
    (hr : ∀ c, (∀ n ≤ X+d, forgetIntegral K (coeff n (reexpand v (2*d) (X+d+1) c)) =
      (D:K) * coeff n (PowerSeries.expand 2 (NeZero.ne 2) f)) →
      finrank K (rowSpan (X+d) (localRows hw b l j s d m L X q N D v c)) + k ≤
        Fintype.card (ι × Fin (L+1))) :
    Approximation (auxRows hw b l j s d m L (removed q d f)) (X+d) (D^m) q e k := by
  obtain ⟨c,hc,he⟩ := initial_approximation hq ho hv σ hf h
  apply rank_approximation (hr c hc)
  intro i
  have hN := (Nat.mul_le_mul_left q (Nat.add_le_add_left (hj i.1) e)).trans hn
  obtain ⟨B,hB,hb⟩ := he (j i.1) e N hN
  have hg : Cleared (X+d) 1 (auxFactors K hw b l j s d m L i) :=
    weight_integral hw _ _ _ _ _ _ _
  exact row_residual D (hj i.1) ((q:K)^e) hb hg hB

end Minors
end MockCoefficients
