module

public import MockCoefficients.Cuspidal

@[expose] public section
noncomputable section
namespace MockCoefficients
open Finset Function


namespace Coordinates
open Complex
open scoped Classical

def rot (v : ℚ) := Complex.exp (2 * Real.pi * I * v)
def affine (a b : ℚ) (z : ℂ) := (a:ℂ) * z + b

theorem finite_order (v : ℚ) : rot v ^ v.den = 1 := by
  rw [rot,← Complex.exp_nat_mul, Rat.cast_def]
  have h : (v.den:ℂ) ≠ 0 := by exact_mod_cast v.den_ne_zero
  apply Complex.exp_eq_one_iff.mpr
  exact ⟨v.num,by field_simp⟩

theorem algebraic_rot (v : ℚ) : IsAlgebraic ℚ (rot v) :=
  .of_pow v.den_pos (by rw [finite_order]; exact isAlgebraic_one)

theorem regular (v : ℚ) : rot v ≠ 0 := Complex.exp_ne_zero _

theorem change_q {w : ℕ} (hw : 0 < w) {a : ℚ} (ha : 0 < a) (b : ℚ) (z : ℂ) :
    Periodic.qParam w (affine a b z) = rot (b/w) *
      Periodic.qParam (w * (a.den:ℝ)) z ^ a.num.toNat := by
  have hw' : (w:ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  have hd : (a.den:ℂ) ≠ 0 := by exact_mod_cast a.den_ne_zero
  have hp : 0 < a.num := Rat.num_pos.mpr ha
  rw [Periodic.qParam,rot,Periodic.qParam,← Complex.exp_nat_mul,← Complex.exp_add]
  congr 1
  unfold affine
  push_cast
  rw [Rat.cast_def a,← Int.cast_natCast a.num.toNat,Int.toNat_of_nonneg hp.le]
  field_simp
  ring

theorem change_power {w : ℕ} (hw : 0 < w) {a : ℚ} (ha : 0 < a) (b : ℚ) (z : ℂ)
    (n : ℤ) :
    Periodic.qParam w (affine a b z) ^ n = rot (b/w) ^ n *
      Periodic.qParam (w * (a.den:ℝ)) z ^ (a.num*n) := by
  have hp : 0 < a.num := Rat.num_pos.mpr ha
  rw [change_q hw ha,mul_zpow,zpow_mul,← zpow_natCast,Int.toNat_of_nonneg hp.le]

theorem algebraic_weight {c : ℂ} (hc : IsAlgebraic ℚ c) (v : ℚ) (n : ℤ) :
    IsAlgebraic ℚ (c * rot v ^ n) := by
  apply hc.mul
  cases n with
  | ofNat n => simpa using (algebraic_rot v).pow n
  | negSucc n =>
    rw [zpow_negSucc]
    exact ((algebraic_rot v).pow _).inv

theorem algebraic_iff {c : ℂ} (hc : IsAlgebraic ℚ c) (hn : c ≠ 0)
    (v : ℚ) (n : ℤ) (x : ℂ) :
    IsAlgebraic ℚ (c * rot v ^ n * x) ↔ IsAlgebraic ℚ x := by
  have ht := algebraic_weight hc v n
  exact ⟨IsAlgebraic.of_mul (mem_nonZeroDivisors_iff_ne_zero.mpr
    (mul_ne_zero hn (zpow_ne_zero _ (regular v)))) ht, ht.mul⟩

end Coordinates

end MockCoefficients
