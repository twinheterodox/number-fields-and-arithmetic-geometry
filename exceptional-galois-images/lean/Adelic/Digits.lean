module

public import Adelic.Assembly

@[expose] public section
namespace Adelic
open Finset

variable {κ : Type} [CommGroup κ] {ℓ h B D : ℕ}

/-- The level-one character at level h is given by this sum. -/
def stride (ℓ h : ℕ) := ∑ i ∈ range h, ℓ^i

def readDigits (ℓ h : ℕ) (d : ℕ → ℕ) := ∑ i ∈ range h, ℓ^i * d i

theorem stride_pos (hℓ : 1 < ℓ) (hh : 0 < h) : 0 < stride ℓ h := by
  unfold stride
  exact sum_pos (fun i _ => Nat.pow_pos (by omega)) ⟨0,mem_range.mpr hh⟩

theorem digit_sum {d : ℕ → ℕ} (hd : ∀ i < h, d i ≤ 2*(B*D)) :
    readDigits ℓ h d ≤ stride ℓ h * (2*(B*D)) := by
  unfold readDigits stride
  rw [sum_mul]
  exact sum_le_sum fun i hi => Nat.mul_le_mul_left _ (hd i (mem_range.mp hi))

/-- An inertia value already fixed by the coefficient Frobenius forces
the higher-level exponent to be a multiple of the level-one stride. -/
theorem descend_digits (hℓ : 1 < ℓ) (hh : 0 < h) {z x : κ} {d : ℕ → ℕ}
    (hz : orderOf z = ℓ^h-1) (hx : x^(ℓ-1) = 1)
    (he : x = z ^ readDigits ℓ h d) (hd : ∀ i < h, d i ≤ 2*(B*D)) :
    ∃ t : ℕ, t ≤ 2*(B*D) ∧ x = (z ^ stride ℓ h)^t := by
  have he' := hx
  rw [he,← pow_mul,← orderOf_dvd_iff_pow_eq_one,hz,
    ← geom_sum_mul_of_one_le hℓ.le h] at he'
  have hp : 0 < ℓ-1 := by omega
  have hm : stride ℓ h ∣ readDigits ℓ h d := Nat.dvd_of_mul_dvd_mul_right hp he'
  obtain ⟨t,ht⟩ := hm
  refine ⟨t,Nat.le_of_mul_le_mul_left ?_ (stride_pos hℓ hh),?_⟩
  · rw [← ht]
    exact digit_sum hd
  · rw [he,ht,pow_mul]

theorem bounded_digit {z a b : κ} {d : ℕ → ℕ} (hℓ : 1 < ℓ) (hh : 0 < h)
    (hz : orderOf z = ℓ^h-1) (ha : a^ℓ = a) (hb : b = z ^ stride ℓ h)
    (he : (a*b^D)^B = z ^ readDigits ℓ h d) (hd : ∀ i < h, d i ≤ 2*(B*D)) :
    ∃ c : ℤ, c.natAbs ≤ B*D ∧ a^B = b^c := by
  have hu : a^(ℓ-1) = 1 := by
    apply mul_right_cancel (b := a)
    rw [← pow_succ,Nat.sub_add_cancel hℓ.le,ha,one_mul]
  have hv : b^(ℓ-1) = 1 := by
    rw [hb,← pow_mul,stride,geom_sum_mul_of_one_le hℓ.le h,← hz,pow_orderOf_eq_one]
  have hx : ((a*b^D)^B)^(ℓ-1) = 1 := by
    rw [pow_right_comm,mul_pow,hu,pow_right_comm b,hv,one_pow,one_mul,one_pow]
  obtain ⟨t,ht,hh'⟩ := descend_digits hℓ hh hz hx he hd
  rw [← hb,mul_pow,← pow_mul,mul_comm D] at hh'
  refine ⟨(t:ℤ) - ↑(B*D),by omega,?_⟩
  rw [zpow_sub,zpow_natCast,zpow_natCast,← hh',mul_inv_cancel_right]

end Adelic
