module

public import MockCoefficients.FrameBudget
public import MockCoefficients.FrameDimension
public import MockCoefficients.FrameWitness
public import MockCoefficients.WronskianConclusion

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace FrameSpan
open Finset Function
open scoped Classical

open Arcs Jet Arithmetic Monodromy Wronskian Minors Coordinates UpperHalfPlane CongruenceSubgroup
open PowerSeries Filter
open Real (log)
open scoped Matrix MatrixGroups Modular ModularForm

variable {K : Type} [Field K] {w M d q r : ℕ} {F G : ℂ → ℂ}
variable {σ : K →+* ℂ} {v : (PowerSeries (IntegralPart K))ˣ} {f : PowerSeries K}

theorem spans_at (h : Maass M r F G) (c : CuspData w d F G)
    (hw : w ≠ 0) (hq : 0 < q)
    (hf : ∀ n, σ (PowerSeries.coeff n f) = inverseBolCoeff w d 0 (multiplied w d r F G) n)
    (hv : X * PowerSeries.map (forgetIntegral K) v.val * thetaSeries K ^ 4 = numerator K) :
    ∃ C, SpanBound σ hw r d q C v f := by
  let A := 4*q^2*w
  let Z := A*M
  have hw' := Nat.pos_of_ne_zero hw
  have hm := h.level
  have hZ : 0 < Z := by unfold Z A; positivity
  have : NeZero q := ⟨hq.ne'⟩
  have hl : Gamma Z ≤ Gamma (4*q^2*w) := gamma_dvd (dvd_mul_right _ _)
  have h₄ : Gamma Z ≤ Gamma 4 := hl.trans (gamma_dvd
    (dvd_mul_of_dvd_left (dvd_mul_right _ _) _))
  have hM : Gamma Z ≤ Gamma M := gamma_dvd (dvd_mul_left _ _)
  obtain ⟨b,hb⟩ := scaled_class h c hf hM
  have hu := map_coord σ hv
  refine ⟨length Z (2+7*r+cost 0 q) b,?_⟩
  intro m _ L N Y D t he
  rw [witness_span σ hw he]
  have ht := witness_class (m := m) (L := L) hw hq h₄ hl hu hb 0 N D
  have hz := pow_ne_zero N (fullFactor_ne hu 0 (origin_ne hw) q)
  exact (class_rank hZ hw' hz ht (Y+d)).trans (dimension_budget Z r m L 0 q N b)

theorem spans (h : Maass M r F G) (c : CuspData w d F G) : Spans w d r F G := by
  intro hw K _ f hf v _ hv
  exact .of_forall fun _ hq _ => spans_at h c hw hq.pos hf hv

theorem nonzero_denominator (h : Maass M r F G) (c : CuspData w d F G)
    (ha : ∀ n : ℕ, 0 < n → positivePart w d r F G n ∈ algs)
    (hg : restrictH G ≠ 0) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      c * X ≤ log (Denom.least (positivePart w d r F G) X) ∧
      log (Denom.least (positivePart w d r F G) X) ≤ C * X :=
  denominator_of_geometry h c ha hg (geometry_of_spans h c hg (spans h c))

end FrameSpan
end MockCoefficients
