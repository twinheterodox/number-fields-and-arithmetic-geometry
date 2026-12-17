module

public import MockCoefficients.TaylorChoice
public import MockCoefficients.TaylorLength
public import MockCoefficients.ThetaDenominator

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Minors
open Finset Function Matrix Module
open scoped Classical

open PowerSeries Arithmetic Jet Monodromy Real Filter
variable {K : Type} [Field K] {w d m q r C A b : ℕ} {a : ℕ → ℂ} {f : PowerSeries K}
variable {v : (PowerSeries (IntegralPart K))ˣ} {σ : K →+* ℂ}

def Multiplicity (hw : w ≠ 0) (r d q C : ℕ) (f : PowerSeries K) :=
  ∀ m, 0 < m → ∃ H, ∀ L X, H + budget r C m * L ≤ X →
    LinearIndependent K (table (X+d) (auxRows hw (baseIndex (r := r) (m := m))
      slopeIndex heightIndex (r*(4*m)) d (4*m) L (removed q d f))).row

def SpanBound (σ : K →+* ℂ) (hw : w ≠ 0) (r d q C : ℕ)
    (v : (PowerSeries (IntegralPart K))ˣ) (f : PowerSeries K) :=
  ∀ m, 0 < m → ∀ (L N X D : ℕ) c,
    (∀ n ≤ X+d, forgetIntegral K (coeff n (reexpand v (2*d) (X+d+1) c)) =
      (D:K) * coeff n (PowerSeries.expand 2 (NeZero.ne 2) f)) →
    finrank ℂ (rowSpan (X+d) (fun i => PowerSeries.map σ
      (localRows hw (baseIndex (r := r) (m := m)) slopeIndex heightIndex
        (r*(4*m)) d (4*m) L X q N D v c i))) ≤ C*(r*(4*m)+1)*(L+N+4*m+1)

theorem window_span {hw : w ≠ 0} (hs : SpanBound σ hw r d q C v f)
    (hm : 0 < m) {L N X : ℕ}
    (hb : C*(r*(4*m)+1)*(L+N+4*m+1) ≤ saving r m L) :
    small_span σ hw (baseIndex (r := r) (m := m)) slopeIndex heightIndex
      (r*(4*m)) d (4*m) L X q N (saving r m L) v f := by
  intro D c hc
  rw [window_size,two_mul]
  exact Nat.add_le_add_right ((hs m hm L N X D c hc).trans hb) _

theorem window_estimates [NumberField K] {hw : w ≠ 0} (hq : q.Prime) (ho : q.Coprime 2)
    (hv : constantCoeff v.val = 1)
    (hf : ∀ n, σ (coeff n f) = inverseBolCoeff w d 0 a n)
    (hC : 0 < C) (hb : 0 < b) (hm : m = 4*C*q*b) (hA : 0 < A)
    (hB : 2*budget r C m ≤ A)
    (ht : Multiplicity hw r d q C f) (hs : SpanBound σ hw r d q C v f) :
    ∀ᶠ X : ℕ in atTop, Estimates hw (baseIndex (r := r) (m := m))
      slopeIndex heightIndex (r*(4*m)) d (4*m) q X (removed q d f) a
      (A:ℝ)⁻¹ 1 ((b:ℝ)*log q / (2*A)) := by
  have hq' := hq.pos
  have hp : 0 < m := by rw [hm]; positivity
  obtain ⟨H,hH⟩ := ht m hp
  filter_upwards [length_bound hA hB H,
    (length_large hA).eventually (span_budget hC hb hq.two_le hm r)] with X hx hl
  exact estimates_of_span hq ho hv σ hf hw _ _ _ height_bound _ (lengthAt A X)
    (Nat.le_succ _) (length_le A X) (length_gain hq.two_le A r m b X)
    (hH _ X hx) (window_span hs hp hl)

end Minors
end MockCoefficients
