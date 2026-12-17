module

public import MockCoefficients.IndexTwo

public import MockCoefficients.TaylorSection

@[expose] public section
noncomputable section
namespace MockCoefficients
open Finset Function


namespace Jet
open Complex Projection Filter
open scoped ComplexConjugate Topology ContDiff Classical

variable {F G : ℂ → ℂ} {z : ℂ} {r : ℕ}

theorem WithShadow.db_section (h : WithShadow r F G) (hz : z ∈ upper) (X : ℂ) :
    db (sectionAt F r X) z = amp r * conj (G z) * (X - conj z)^r := by
  change diff I _ z = _
  rw [section_diff (h.smooth z hz),
    show X - conj z = X - z + delta z by unfold delta; ring, add_pow, Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [show diff I (mono j X) z = 0 from db_holo (mono_holo _ _ _),
    show diff I (dz^[j] F) z = _ from h.db_iter j hz,Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul,factor,mono,mul_zero,add_zero]
  have hn : (j.factorial:ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  field_simp

attribute [local instance 2000] MockCoefficients.numeralTwo in
def scale := 2 * Real.pi * I
def bol (r : ℕ) (F : ℂ → ℂ) (z : ℂ) := dz^[r+1] F z / scale^(r+1)

theorem scale_ne : scale ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero

theorem WithShadow.bol_holo (h : WithShadow r F G) (hz : z ∈ upper) :
    DifferentiableAt ℂ (bol r F) z :=
  (h.holomorphic hz).div_const _

/-- Equation for the differential of the Taylor section, evaluated on an
arbitrary real tangent vector v represented as a complex number. -/
theorem WithShadow.exact_differential (h : WithShadow r F G) (hz : z ∈ upper) (X v : ℂ) :
    fderiv ℝ (sectionAt F r X) z v =
      (scale^(r+1) / r.factorial * bol r F z * (X-z)^r) * v +
      (I / (2*(2*I)^r) * conj (G z) * (X-conj z)^r) * conj v := by
  rw [split,dz_section (h.smooth z hz),h.db_section hz,amp,mono,bol]
  have hn := scale_ne
  have hf : (r.factorial:ℂ) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
  field_simp

end Jet

end MockCoefficients
