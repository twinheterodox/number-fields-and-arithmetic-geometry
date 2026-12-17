module

public import MockCoefficients.Shears

@[expose] public section
noncomputable section
namespace MockCoefficients
open Finset Function


open IntermediateField
variable {K E : IntermediateField ℚ ℂ} {α β t b d : ℂ}

theorem mem_algebraic (h : b ∈ E) : IsAlgebraic E b :=
  isAlgebraic_algebraMap (⟨b,h⟩ : E)

/-- Affine change of a transcendental parameter with coefficients in the base field. -/
theorem transcendental_affine (hb : b ∈ E) (hd : d ∈ E) (hz : d ≠ 0)
    (ht : Transcendental E t) : Transcendental E (b + d*t) := by
  intro ha
  apply ht
  apply IsAlgebraic.of_mul (mem_nonZeroDivisors_iff_ne_zero.mpr hz) (mem_algebraic hd)
  simpa using ha.sub (mem_algebraic hb)

/-- The coefficients of the affine change determined by the twisted class. -/
theorem twist_affine (hb : b ∈ K) (hd : d ∈ K)
    (ht : Transcendental K t) (he : b + t = d * β) :
    ∃ A C : ℂ, A ∈ K ∧ C ∈ K ∧ C ≠ 0 ∧ β = A + C*t := by
  have hn : d ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at he
    exact ht (mem_algebraic (show t ∈ K by rw [eq_neg_of_add_eq_zero_right he]; exact K.neg_mem hb))
  refine ⟨b/d, d⁻¹, K.div_mem hb hd, K.inv_mem hd, inv_ne_zero hn, ?_⟩
  rw [← div_eq_inv_mul, ← add_div, he, mul_div_cancel_left₀ _ hn]

theorem affine_generators (hb : b ∈ K) (hd : d ∈ K) (hz : d ≠ 0)
    (he : α = b + d*t) :
    α ∈ K ↔ t ∈ K := by
  rw [he]
  constructor
  · intro h
    simpa [hz] using K.div_mem (K.sub_mem h hb) hd
  · exact fun h => K.add_mem hb (K.mul_mem hd h)

theorem affine_span (hb : b ∈ K) (hd : d ∈ K) (hz : d ≠ 0)
    (he : α = b + d*t) :
    ∃ u v : ℂ, u ∈ K ∧ v ∈ K ∧ t = u + v*α := by
  refine ⟨-b/d, d⁻¹, K.div_mem (K.neg_mem hb) hd, K.inv_mem hd, ?_⟩
  rw [← div_eq_inv_mul, ← add_div, he, neg_add_cancel_left, mul_div_cancel_left₀ _ hz]

/-- The one-class zero test and generation by the first positive coefficient.
The sequence is indexed from zero, as in the expansion lemma. -/
theorem one_class {a b d : ℕ → ℂ} (hKE : K ≤ E) (ht : Transcendental E t)
    (hb : ∀ n, b n ∈ K) (hd : ∀ n, d n ∈ K) (hz : d 0 ≠ 0)
    (ha : ∀ n, a n = b n + d n * t) :
    Transcendental E (a 0) ∧ (∀ n, a n ∉ K ↔ d n ≠ 0) ∧
    ∀ n, ∃ u v : ℂ, u ∈ K ∧ v ∈ K ∧ a n = u + v * a 0 := by
  have he (n : ℕ) (hn : d n ≠ 0) : Transcendental E (a n) := by
    rw [ha n]
    exact transcendental_affine (hKE (hb n)) (hKE (hd n)) hn ht
  refine ⟨he 0 hz, fun n => ⟨fun hn h => hn ?_, fun h hn => he n h (mem_algebraic (hKE hn))⟩, ?_⟩
  · simpa [ha n,h] using hb n
  · obtain ⟨u,v,hu,hv,hte⟩ := affine_span (hb 0) (hd 0) hz (ha 0)
    intro n
    refine ⟨b n + d n * u, d n * v, K.add_mem (hb n) (K.mul_mem (hd n) hu),
      K.mul_mem (hd n) hv, ?_⟩
    rw [ha n,hte]
    ring

end MockCoefficients
