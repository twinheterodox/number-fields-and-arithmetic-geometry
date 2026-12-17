module

public import MockCoefficients.Saddle
public import MockCoefficients.ArcSum

@[expose] public section
noncomputable section
namespace MockCoefficients
open Finset Function


namespace Arcs
open Complex Filter MeasureTheory
open scoped Topology

theorem phase_cancel (s u b : ℝ) (hs : 0 < s) :
    -(b : ℂ) / s^2 - I * (b : ℂ) / s^4 * (s^3 * u) =
    -I * (b : ℂ) / (s^2 * (((s*u : ℝ) : ℂ) + I)) +
      (↑(-b * u^2) : ℂ) / denom (s*u) := by
  have h₀ : (s : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs.ne'
  have hd := denom_ne (s*u)
  have hc := shifted_ne (s*u)
  rw [ofReal_mul] at hc
  rw [ofReal_mul, ofReal_mul, ofReal_neg, ofReal_pow]
  field_simp
  simp only [denom,ofReal_mul]
  ring_nf
  simp [I_sq]
  ring

def freqArg (n : ℕ) (x : ℝ) := -(2 : ℂ) * Real.pi * I * n * x

def root (x : ℝ) := Complex.exp (freqArg 1 x)

def wave (k n : ℕ) (b s : ℝ) (H : ℂ → ℂ) (x : ℝ) : ℂ :=
  ((s : ℂ)^2)^k * H (x + (s:ℂ)^2 * I) *
    Complex.exp (-(b : ℂ) / s^2 + freqArg n x)

def amplitude (k : ℕ) (b α s : ℝ) (H : ℂ → ℂ) (u : ℝ) : ℂ :=
  let w := (s:ℂ)^2 * (((s*u:ℝ) : ℂ) + I)
  H (α + w) * w^k * Complex.exp (-I * (b:ℂ) / w)

theorem exponential_split (α b s u : ℝ) {n : ℕ} (hs : 0 < s)
    (hn : 2 * Real.pi * n * s^4 = b) :
    Complex.exp (-(b:ℂ) / s^2 + freqArg n (α + s^3*u)) =
    Complex.exp (-I * (b:ℂ) / (s^2 * (((s*u:ℝ) : ℂ) + I))) *
    Complex.exp ((↑(-b*u^2):ℂ) / denom (s*u)) * root α ^ n := by
  have hc : 2 * (Real.pi:ℂ) * n = (b:ℂ) / (s:ℂ)^4 := by
    rw [eq_div_iff (pow_ne_zero _ (ofReal_ne_zero.mpr hs.ne'))]
    exact_mod_cast hn
  rw [root,← Complex.exp_nat_mul,← Complex.exp_add,← Complex.exp_add,← phase_cancel _ _ _ hs,mul_div_assoc I,← hc]
  congr 1
  simp only [freqArg,Nat.cast_one,ofReal_add,ofReal_mul,ofReal_pow]
  ring

end Arcs


namespace Arcs
open Complex

theorem wave_eq (k : ℕ) (H : ℂ → ℂ) (α b s u : ℝ) {n : ℕ} (hs : 0 < s)
    (hn : 2 * Real.pi * n * s^4 = b) :
    wave k n b s H (α + s^3*u) =
      amplitude k b α s H u * kernel k b s u * root α ^ n := by
  have hw : ((↑(α + s^3*u) : ℂ) + s^2 * I) =
      α + (s:ℂ)^2 * (((s*u:ℝ):ℂ) + I) := by push_cast; ring
  rw [wave,hw,exponential_split _ _ _ _ hs hn,amplitude,kernel]
  rw [mul_pow,inv_pow]
  have hc := pow_ne_zero k (shifted_ne (s*u))
  field_simp

end Arcs


namespace Arcs
open Complex MeasureTheory

def arc (α s : ℝ) := {x : ℝ | |x-α| ≤ s^2}

theorem measurable_arc (α s : ℝ) : MeasurableSet (arc α s) :=
  measurableSet_le (by fun_prop) measurable_const

theorem arc_preimage (α s : ℝ) (hs : 0 < s) :
    (fun u => α + s^3*u) ⁻¹' arc α s = zone s := by
  ext u
  change |α + s^3*u - α| ≤ s^2 ↔ |s*u| ≤ 1
  rw [add_sub_cancel_left,show s^3*u = s^2*(s*u) by ring, abs_mul, abs_of_nonneg (sq_nonneg s)]
  simpa only [mul_one] using (mul_le_mul_iff_right₀ (sq_pos_of_pos hs) (b := |s*u|) (c := 1))

theorem rescale_arc (f : ℝ → ℂ) (α s : ℝ) (hs : 0 < s) :
    ((s:ℂ)^3)⁻¹ * (∫ x in arc α s, f x) = ∫ u in zone s, f (α + s^3*u) := by
  let g := (arc α s).indicator f
  have he := Measure.integral_comp_mul_left (fun x => g (α+x)) (s^3)
  rw [integral_add_left_eq_self g, abs_of_pos (by positivity), real_smul,ofReal_inv,ofReal_pow] at he
  rw [← integral_indicator (measurable_arc _ _),← he,
    ← integral_indicator (measurable_zone _),← arc_preimage α s hs]
  exact integral_congr_ae (ae_of_all _ fun _ =>
    (Set.indicator_comp_right (fun u => α + s^3*u) (s := arc α s) (g := f)).symm)

theorem one_arc (k : ℕ) (H : ℂ → ℂ) (α b s : ℝ) {n : ℕ} (hs : 0 < s)
    (hn : 2 * Real.pi * n * s^4 = b) :
    ((s:ℂ)^3)⁻¹ * (∫ x in arc α s, wave k n b s H x) =
      major k b s (amplitude k b α s H) * root α ^ n := by
  rw [rescale_arc _ _ _ hs,major,← integral_mul_const]
  exact integral_congr_ae (ae_of_all _ fun u => wave_eq _ _ _ _ _ u hs hn)

end Arcs

end MockCoefficients
