module

public import MockCoefficients.TaylorLimit
public import MockCoefficients.TaylorIndependent

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Minors
open Finset Function Matrix Module
open scoped Classical

open PowerSeries Arithmetic Jet Monodromy Real Filter Arcs Coordinates
variable {w d M r : ℕ} {F G : ℂ → ℂ}

/-- The two geometric estimates needed for the first primitive. -/
def Geometry (w d r : ℕ) (F G : ℂ → ℂ) :=
  ∀ (hw : w ≠ 0) (K : IntermediateField ℚ ℂ), FiniteDimensional ℚ K →
  ∀ f : PowerSeries K, (∀ n, K.val.toRingHom (PowerSeries.coeff n f) =
      inverseBolCoeff w d 0 (multiplied w d r F G) n) →
  ∀ v : (PowerSeries (IntegralPart K))ˣ, constantCoeff v.val = 1 →
    X * PowerSeries.map (forgetIntegral K) v.val * thetaSeries K ^ 4 = numerator K →
  ∀ᶠ q : ℕ in atTop, q.Prime → AllWindows hw r d q f →
    ∃ C, 0 < C ∧ Multiplicity hw r d q C f ∧ SpanBound K.val.toRingHom hw r d q C v f

theorem denominator_of_geometry (h : Maass M r F G) (c : CuspData w d F G)
    (ha : ∀ n : ℕ, 0 < n → positivePart w d r F G n ∈ algs)
    (hg : restrictH G ≠ 0) (he : Geometry w d r F G) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      c * X ≤ log (Denom.least (positivePart w d r F G) X) ∧
      log (Denom.least (positivePart w d r F G) X) ≤ C * X := by
  obtain ⟨K,hK,f,hf⟩ := undepleted_field h c ha
  have : NumberField K := NumberField.of_module_finite ℚ K
  have hw : w ≠ 0 := (show 0 < w by exact_mod_cast c.width).ne'
  obtain ⟨v,hv,hU⟩ := coordinate_unit K
  obtain ⟨Q,hQ⟩ := eventually_atTop.mp ((all_independent h c hg hw hf).and
    (he hw K hK f hf v hv hU))
  obtain ⟨q,hq,hp⟩ := Nat.exists_infinite_primes (max Q 3)
  obtain ⟨hi,ht⟩ := hQ q ((le_max_left _ _).trans hq)
  have hq' : 2 < q := (le_max_right Q 3).trans hq
  have ho := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) hq')
  obtain ⟨C,hC,h₁,h₂⟩ := ht hp hi
  exact denominator_of_bounds h c ha hp ho hv hf hC h₁ h₂

end Minors
end MockCoefficients
