module

public import MockCoefficients.NumberField
public import MockCoefficients.ThetaLinear
public import MockCoefficients.ThetaProducts
public import MockCoefficients.MinorStabilize

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Monodromy
open Polynomial Finset Function
open scoped Classical

open Arcs Jet CongruenceSubgroup
open OAI.NumberTheory.Transcendence.MumfordTate.CForms
open scoped Matrix MatrixGroups Modular ModularForm

variable {M r : ℕ} {Γ : Subgroup Change} {A : Change → TensorIndex r → ℂ}

open Minors Arithmetic Filter Coordinates
variable {w d q : ℕ} {F G : ℂ → ℂ}

theorem primitive_in_field {K : IntermediateField ℚ ℂ} {a : ℕ → ℂ}
    (ha : ∀ n, a n ∈ K) (w d q : ℕ) (n : ℕ) :
    inverseBolCoeff w d 0 (deplete d q a) n ∈ K := by
  simp only [inverseBolCoeff,Complex.ofReal_natCast,zero_add,pow_one]
  apply K.mul_mem
  · unfold deplete
    split
    · exact K.zero_mem
    · exact ha n
  · exact K.div_mem (K.natCast_mem w)
      (K.sub_mem (K.natCast_mem n) (K.natCast_mem d))

theorem series_field (h : Maass M r F G) (c : CuspData w d F G)
    (ha : ∀ n : ℕ, 0 < n → positivePart w d r F G n ∈ algs) :
    ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧
      ∀ q, ∃ f : PowerSeries K, ∀ n, K.val.toRingHom (PowerSeries.coeff n f) =
        inverseBolCoeff w d 0 (deplete d q (multiplied w d r F G)) n := by
  obtain ⟨K,hK,h₁,_⟩ := coefficient_number_field h c ha
  refine ⟨K,hK,fun q => ⟨PowerSeries.mk (fun n => ⟨_,primitive_in_field h₁ w d q n⟩),?_⟩⟩
  intro n
  rw [PowerSeries.coeff_mk]
  rfl

theorem independent_depleted (h : Maass M r F G) (c : CuspData w d F G)
    (hg : restrictH G ≠ 0) (hw : w ≠ 0) {K ι : Type} [Field K] [Fintype ι] (σ : K →+* ℂ) :
    ∀ᶠ q : ℕ in atTop, ∀ f : PowerSeries K, (∀ n, σ (PowerSeries.coeff n f) =
        inverseBolCoeff w d 0 (deplete d q (multiplied w d r F G)) n) →
      ∀ (a b j : ι → ℕ), Injective (fun i => (a i,b i,j i)) → ∀ s m,
      (∀ i, b i ≤ s) → (∀ i, j i ≤ m) → ∀ L,
        LinearIndependent K (auxRows hw a b j s d m L f) := by
  filter_upwards [depleted_independent h c hg,eventually_gt_atTop 0] with q he hq
  obtain ⟨H,hH,hind⟩ := he
  let N := 4 * (M*q^2)
  have : NeZero N := ⟨(mul_pos (by decide : 0 < 4) (mul_pos h.level (pow_pos hq _))).ne'⟩
  have h₄ : Gamma N ≤ Gamma 4 := gamma_dvd (dvd_mul_right _ _)
  have hm : Gamma N ≤ Gamma (M*q^2) := gamma_dvd (dvd_mul_left _ _)
  intro f hf a b j hi s m hb hj L
  have hs : FourierAt w d H (fun n => σ (PowerSeries.coeff n f)) := by
    rw [funext hf]
    exact hH
  exact aux_independent hs hi hb hj hw h₄
    (fun z hz => hind N _ le_rfl hm _ z (theta_frame h₄ hz.1 hz.2)) L

end Monodromy
end MockCoefficients
