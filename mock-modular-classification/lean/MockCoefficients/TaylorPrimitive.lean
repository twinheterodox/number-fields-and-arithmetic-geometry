module

public import MockCoefficients.TaylorCut
public import MockCoefficients.ThetaField
public import MockCoefficients.ThetaDeterminant

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Minors
open Finset Function Matrix Module
open scoped Classical

open PowerSeries Arithmetic Jet Arcs Coordinates Monodromy
variable {K : Type} [Field K] {q w d M r X D : ℕ} {a : ℕ → ℂ} {F G : ℂ → ℂ}

theorem undepleted_field (h : Maass M r F G) (c : CuspData w d F G)
    (ha : ∀ n : ℕ, 0 < n → positivePart w d r F G n ∈ algs) :
    ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧
      ∃ f : PowerSeries K, ∀ n, K.val.toRingHom (PowerSeries.coeff n f) =
        inverseBolCoeff w d 0 (multiplied w d r F G) n := by
  obtain ⟨K,hK,hf⟩ := series_field h c ha
  obtain ⟨f,he⟩ := hf 0
  refine ⟨K,hK,f,fun n => ?_⟩
  rw [he]
  by_cases hn : n = d
  · simp [hn,inverseBolCoeff]
  · simp [inverseBolCoeff,deplete,Nat.ModEq,hn]

theorem removed_primitive (σ : K →+* ℂ) {f : PowerSeries K}
    (hf : ∀ n, σ (PowerSeries.coeff n f) = inverseBolCoeff w d 0 a n) (q n : ℕ) :
    σ (PowerSeries.coeff n (removed q d f)) =
      inverseBolCoeff w d 0 (deplete d q a) n := by
  rw [removed_coeff]
  split
  next hn => simp [inverseBolCoeff,deplete,hn]
  next hn => simp [hf,inverseBolCoeff,deplete,hn]

theorem cleared_initial [NumberField K] (σ : K →+* ℂ) {f : PowerSeries K}
    (hf : ∀ n, σ (PowerSeries.coeff n f) = inverseBolCoeff w d 0 a n)
    (h : Denom.ClearsFull (integralNeg w d a) (integralPos w d a) X D) :
    Cleared (X+d) D f := by
  intro n hn
  let φ : K →ₐ[ℤ] ℂ := σ.toIntAlgHom
  apply (isIntegral_algHom_iff φ φ.injective).mp
  change IsIntegral ℤ (σ _)
  rw [map_mul,map_natCast,hf]
  exact inverse_clear h hn

theorem remove_reindex {R : Type} [CommRing R] (f : PowerSeries R)
    (d : ℕ) (hq : q.Coprime 2) :
    removed q (2*d) (PowerSeries.expand 2 (NeZero.ne 2) f) =
      PowerSeries.expand 2 (NeZero.ne 2) (removed q d f) := by
  ext n
  rw [removed_coeff]
  by_cases hn : 2 ∣ n
  · obtain ⟨m,rfl⟩ := hn
    have he : 2*m ≡ 2*d [MOD q] ↔ m ≡ d [MOD q] :=
      ⟨Nat.ModEq.cancel_left_of_coprime hq,fun h => h.mul_left 2⟩
    simp only [coeff_expand_mul,removed_coeff,he]
  · simp only [coeff_expand_of_not_dvd _ _ _ hn,ite_self]

end Minors
end MockCoefficients
