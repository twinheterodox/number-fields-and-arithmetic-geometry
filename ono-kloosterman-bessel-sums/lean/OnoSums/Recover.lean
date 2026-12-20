module

public import OnoSums.Columns

@[expose] public section
noncomputable section
namespace OnoSums

open IntermediateField Real
abbrev tau : ℂ := (π:ℂ)

theorem tau_ne : tau ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero

theorem diagonal_mem (s : Sign) (m n : ℕ) (E : IntermediateField A ℂ) :
    diagonal s m n ∈ E := by
  cases s
  · exact E.zero_mem
  · by_cases e : m = n <;> simp [diagonal,e]

theorem factor_in (p : WeightLevel) (m n : ℕ) (E : IntermediateField A ℂ) :
    (factor p m n : ℂ) ∈ E := alg_mem E ⟨_, factor_mem p m n⟩

variable {I : Type} [Fintype I] {a : Fourier} {p : WeightLevel}
  {d : PlaneData I} (h : d.Comparison a p) (hx : expansion a)

include hx in
theorem bessel_iff {p : WeightLevel} (s : Sign) (m n : ℕ+) (E : IntermediateField A ℂ)
    (ht : tau ∈ E) : (series s p m n : ℂ) ∈ E ↔ a p s m n ∈ E := by
  -- The Fourier expansion is the only analytic input to this conversion.
  rw [hx p s m n m.prop n.prop]
  have hmul := E.mul_mem ht (factor_in p m n E)
  constructor
  · exact fun hb => E.add_mem (diagonal_mem ..) (E.mul_mem hmul hb)
  intro ha
  have he := E.sub_mem ha (diagonal_mem s m n E)
  rw [add_sub_cancel_left] at he
  change tau * (factor p m n : ℂ) * series s p m n ∈ E at he
  have he' := E.div_mem he hmul
  have hn : tau * (factor p m n : ℂ) ≠ 0 := mul_ne_zero tau_ne (factor_ne p m.prop n.prop)
  exact (show (tau * (factor p m n : ℂ)) * series s p m n / (tau * (factor p m n : ℂ)) = (series s p m n : ℂ) from mul_div_cancel_left₀ _ hn) ▸ he'

namespace PlaneData
include h hx

theorem scaled (s : Sign) (m n : ℕ+) :
    (factor p m n : ℂ) * series s p m n =
      (d.extra s m n : ℂ) * tau⁻¹ +
        row (d.u n) (fun i => d.cusp s m i * tau⁻¹) := by
  have he : (d.extra s m n : ℂ) = (d.offset s m n : ℂ) - diagonal s m n := by
    cases s
    · simp [extra,diagonal]
    · by_cases e : m = n
      · simp [extra,diagonal,e]
      · have e' : (m:ℕ) ≠ n := fun h' => e (Subtype.ext h')
        simp [extra,diagonal,e,e']
  have hr : row (d.u n) (fun i => d.cusp s m i * tau⁻¹) =
      row (d.u n) (d.cusp s m) * tau⁻¹ := by simp [row,Finset.sum_mul,mul_assoc]
  rw [hr,he,← add_mul,sub_add_eq_add_sub,← h.coefficients,
    hx p s m n m.prop n.prop, add_sub_cancel_left]
  change _ = tau * _ * _ * tau⁻¹
  rw [mul_assoc tau,mul_comm tau,mul_inv_cancel_right₀ tau_ne]

theorem recover (s : Sign) (m : ℕ+) (E : IntermediateField A ℂ)
    (hout : Outside d.u (d.extra s m))
    (hb : ∀ n : ℕ+, (series s p m n : ℂ) ∈ E) : tau ∈ E := by
  have hi : tau⁻¹ ∈ E := by
    apply read_extra (v := fun i => d.cusp s m i * tau⁻¹) hout
    intro n
    rw [← scaled h hx]
    exact E.mul_mem (factor_in p m n E) (hb n)
  simpa using E.inv_mem hi

end PlaneData
end OnoSums
