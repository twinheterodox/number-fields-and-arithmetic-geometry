module

public import MockCoefficients.CuspPrimitive

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Jet
open Complex Projection Filter Function
open scoped ComplexConjugate Topology ContDiff Classical

open UpperHalfPlane hiding I
open Arcs Coordinates Finset
open scoped Modular ModularForm

variable {M r q w d : ℕ} {F G : ℂ → ℂ} {z : ℂ}

variable {t : ℝ} {a : ℕ → ℂ}

theorem norm_diff_nat (n d : ℕ) (hne : n ≠ d) : 1 ≤ ‖(n:ℂ)-d‖ := by
  rw [← Int.cast_natCast (R := ℂ) n,← Int.cast_natCast (R := ℂ) d,← Int.cast_sub,
    Complex.norm_intCast,← Int.cast_abs]
  have hn : (n:ℤ) - (d:ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  exact_mod_cast Int.one_le_abs hn

def inverseBolCoeff (t : ℝ) (d r : ℕ) (a : ℕ → ℂ) (n : ℕ) :=
  a n * ((t:ℂ) / ((n:ℂ)-d))^(r+1)

theorem inverseBolCoeff_norm (t : ℝ) (d r : ℕ) (a : ℕ → ℂ) (n : ℕ) :
    ‖inverseBolCoeff t d r a n‖ ≤ ‖a n‖ * ‖(t:ℂ)‖^(r+1) := by
  rw [inverseBolCoeff,norm_mul,norm_pow,norm_div]
  by_cases hn : n = d
  · subst n
    simp
    positivity
  have hd := div_le_self (norm_nonneg (t:ℂ)) (norm_diff_nat n d hn)
  gcongr

theorem FourierAt.periodic (h : FourierAt t d F a) (hz : z ∈ upper) : F (z+t) = F z := by
  have hp := QSeries.period h hz
  rw [shift_param h.expansion.width] at hp
  exact mul_left_cancel₀ (pow_ne_zero _ (Periodic.qParam_ne_zero _)) hp

/-- Invert Bol on a Laurent expansion of zero residue at a cusp of
arbitrary width, including all polar terms. -/
theorem FourierAt.inverse_bol (h : FourierAt t d F a) (ha : a d = 0) (r : ℕ) :
    ∃ P, FourierAt t d P (inverseBolCoeff t d r a) ∧ Solution r P F 0 := by
  let b := inverseBolCoeff t d r a
  let P (z : ℂ) := (∑' n, b n * Periodic.qParam t z ^ n) / Periodic.qParam t z ^ d
  have hp : FourierAt t d P b := by
    refine ⟨h.expansion.width,fun u hu => ?_⟩
    unfold P
    rw [mul_div_cancel₀ _ (pow_ne_zero d (Periodic.qParam_ne_zero _))]
    apply Summable.hasSum
    apply Summable.of_norm_bounded ((h.sum u hu).summable.norm.mul_right (‖(t:ℂ)‖^(r+1)))
    intro n
    rw [norm_mul,norm_mul,mul_right_comm ‖a n‖]
    exact mul_le_mul_of_nonneg_right (inverseBolCoeff_norm t d r a n) (norm_nonneg _)
  refine ⟨P,hp,holo_shadow r (fun _ hu => hp.holo hu),fun u hu => ?_⟩
  have hw : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr h.expansion.width.ne'
  have he (n : ℕ) : (((n:ℂ)-d)/t)^(r+1) * b n = a n := by
    by_cases hn : n = d
    · subst n
      simp [b,inverseBolCoeff,ha]
    have hne : (n:ℂ)-d ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hn)
    unfold b inverseBolCoeff
    rw [mul_left_comm,← mul_pow,div_mul_div_cancel₀ hw,div_self hne,one_pow,mul_one]
  have hh := hp.bol r
  simp only [he] at hh
  exact mul_left_cancel₀ (pow_ne_zero d (Periodic.qParam_ne_zero u))
    ((hh.sum u hu).unique (h.sum u hu))

end Jet
end MockCoefficients
