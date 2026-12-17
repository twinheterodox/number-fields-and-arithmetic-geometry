module

public import MockCoefficients.MinorEmbedding
public import MockCoefficients.MinorArch

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Minors
open Finset Function Matrix Module
open scoped Classical

open Real
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] [NumberField K]
variable {D q e k : ℕ} {U : ℝ} {M : Matrix I I K}

theorem Approximated.height (h : Approximated M D q e k)
    (hD : 0 < D) (hq : 0 < q) (hn : M.det ≠ 0) (hu : 0 < U)
    (hb : ∀ σ : K →+* ℂ, ∀ i j, ‖σ (M i j)‖ ≤ U) :
    (e:ℝ) * k * log q ≤ Fintype.card I * log D +
      log (Nat.factorial (Fintype.card I)) + Fintype.card I * log U := by
  obtain ⟨σ,hσ⟩ := h.lower hD hq hn
  have he := hσ.trans (mul_le_mul_of_nonneg_left (det_bound_embedding σ (hb σ)) (by positivity))
  have hf : 0 < (Nat.factorial (Fintype.card I):ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hlog := log_le_log (by positivity) he
  rw [log_mul (by positivity) (by positivity),log_mul hf.ne' (by positivity),
    log_pow,log_pow,log_pow,Nat.cast_mul,← add_assoc] at hlog
  exact hlog

theorem lower_from_minor {X r C : ℕ} {δ : ℝ} [Nonempty I]
    (h : Approximated M (C * D ^ r) q e k)
    (hD : 0 < D) (hc : 0 < C) (hr : 0 < r) (hq : 0 < q) (hn : M.det ≠ 0)
    (hu : 0 < U) (hb : ∀ σ : K →+* ℂ, ∀ i j, ‖σ (M i j)‖ ≤ U)
    (he : Fintype.card I * (log C + r * (δ * X)) + log (Nat.factorial (Fintype.card I)) +
      Fintype.card I * log U ≤ (e:ℝ) * k * log q) : δ * X ≤ log D := by
  have ht := he.trans (h.height (by positivity) hq hn hu hb)
  rw [Nat.cast_mul,Nat.cast_pow,log_mul (by positivity) (by positivity),log_pow] at ht
  have hI : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  exact le_of_mul_le_mul_left (le_of_add_le_add_left
    (le_of_mul_le_mul_left (le_of_add_le_add_right (le_of_add_le_add_right ht)) hI)) hr'

end Minors
end MockCoefficients
