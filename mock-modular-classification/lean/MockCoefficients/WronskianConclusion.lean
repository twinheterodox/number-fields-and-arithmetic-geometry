module

public import MockCoefficients.WronskianDepleted
public import MockCoefficients.TaylorConclusion

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Wronskian
open Finset Function
open scoped Classical

open Arcs Jet Arithmetic Minors Monodromy Coordinates PowerSeries UpperHalfPlane CongruenceSubgroup Filter
open scoped Matrix MatrixGroups Modular ModularForm

variable {r M w d : ℕ} {F G : ℂ → ℂ} {K : Type} [Field K]

theorem eventual_multiplicity (h : Maass M r F G) (c : CuspData w d F G)
    (hg : restrictH G ≠ 0) (hw : w ≠ 0) {f : PowerSeries K} {σ : K →+* ℂ}
    (hf : ∀ n, σ (PowerSeries.coeff n f) = inverseBolCoeff w d 0 (multiplied w d r F G) n) :
    ∀ᶠ q : ℕ in atTop, ∀ C, 2*w*(Gamma (4*(M*q^2))).index ≤ C →
      Multiplicity hw r d q C f := by
  filter_upwards [depleted_independent h c hg,eventually_gt_atTop 0] with q he hq
  obtain ⟨H,hH,hind⟩ := he
  let N := 4 * (M*q^2)
  have : NeZero N := ⟨(mul_pos (by decide : 0 < 4) (mul_pos h.level (pow_pos hq _))).ne'⟩
  have h₄ : Gamma N ≤ Gamma 4 := gamma_dvd (dvd_mul_right _ _)
  have hm : Gamma N ≤ Gamma (M*q^2) := gamma_dvd (dvd_mul_left _ _)
  have hs : FourierAt w d H (fun n => σ (PowerSeries.coeff n (removed q d f))) := by
    rw [funext (removed_primitive σ hf q)]
    exact hH
  obtain ⟨hb,D,hD⟩ := depleted_bounds σ h c hq hH
  exact fun _ hC => multiplicity hw h₄ hD
    (fun z hz => hind N _ le_rfl hm _ z (theta_frame h₄ hz.1 hz.2)) hs hb hC

theorem span_mono {hw : w ≠ 0} {σ : K →+* ℂ} {C A q : ℕ} {f : PowerSeries K}
    {v : (PowerSeries (IntegralPart K))ˣ}
    (hs : SpanBound σ hw r d q C v f) (hl : C ≤ A) : SpanBound σ hw r d q A v f := by
  intro m hm L N X D c hc
  exact (hs m hm L N X D c hc).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hl))

def Spans (w d r : ℕ) (F G : ℂ → ℂ) :=
  ∀ (hw : w ≠ 0) (K : IntermediateField ℚ ℂ), FiniteDimensional ℚ K →
  ∀ f : PowerSeries K, (∀ n, K.val.toRingHom (PowerSeries.coeff n f) =
      inverseBolCoeff w d 0 (multiplied w d r F G) n) →
  ∀ v : (PowerSeries (IntegralPart K))ˣ, PowerSeries.constantCoeff v.val = 1 →
    PowerSeries.X * PowerSeries.map (forgetIntegral K) v.val * thetaSeries K ^ 4 = numerator K →
  ∀ᶠ q : ℕ in atTop, q.Prime → AllWindows hw r d q f →
    ∃ C, SpanBound K.val.toRingHom hw r d q C v f

theorem geometry_of_spans (h : Maass M r F G) (c : CuspData w d F G) (hg : restrictH G ≠ 0)
    (hs : Spans w d r F G) : Geometry w d r F G := by
  intro hw K hK f hf v hv hU
  filter_upwards [eventual_multiplicity h c hg hw hf,hs hw K hK f hf v hv hU] with q ht hh
  intro hq hi
  obtain ⟨C,hC⟩ := hh hq hi
  let A := 2*w*(Gamma (4*(M*q^2))).index
  exact ⟨A+C+1,by omega,ht _ (show A ≤ A+C+1 by omega),span_mono hC (by omega)⟩

end Wronskian
end MockCoefficients
