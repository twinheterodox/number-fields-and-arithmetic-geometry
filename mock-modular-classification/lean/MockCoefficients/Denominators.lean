module

public import MockCoefficients.Single
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

@[expose] public section
noncomputable section
namespace MockCoefficients
open Finset Function


namespace Denom
open Filter Chebyshev Real
open scoped Classical

/-- The paper considers only indices 1 to X, including when the expansion
has a polar part. -/
def Clears (a : ℕ → ℂ) (X D : ℕ) : Prop :=
  0 < D ∧ ∀ n ∈ Icc 1 X, IsIntegral ℤ ((D : ℂ) * a n)

def least (a : ℕ → ℂ) (X : ℕ) : ℕ :=
  if h : ∃ D, Clears a X D then Nat.find h else 0

variable {a : ℕ → ℂ} {X D w r L : ℕ}

theorem minimal (h : Clears a X D) :
    Clears a X (least a X) ∧ least a X ≤ D := by
  have he : ∃ d, Clears a X d := ⟨D,h⟩
  rw [least, dite_eq_left he]
  exact ⟨Nat.find_spec he, Nat.find_min' he h⟩

/-- The kth jet coefficient at positive index n and cusp width w. -/
def jet (k w : ℕ) (a : ℕ → ℂ) (n : ℕ) : ℂ := ((n : ℂ) / w)^k * a n

theorem clears_jet (h : Clears a X D) (hw : 0 < w) (r : ℕ) :
    Clears (jet r w a) X (w ^ r * D) := by
  refine ⟨by have := h.1; positivity, fun n hn => ?_⟩
  have hw' : (w : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  have e : ((w ^ r * D : ℕ) : ℂ) * jet r w a n =
      ((n ^ r : ℕ) : ℂ) * ((D : ℂ) * a n) := by
    simp only [jet, Nat.cast_mul, Nat.cast_pow, div_pow]
    field_simp
  rw [e]
  exact (isIntegral_natCast _).mul (h.2 n hn)

theorem clear_individual (hw : 0 < w) (h : IsIntegral ℤ ((L : ℂ) * jet r w a D)) :
    IsIntegral ℤ (((L * D ^ r : ℕ) : ℂ) * a D) := by
  have hw' : (w : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  have e : ((L * D ^ r : ℕ) : ℂ) * a D =
      ((w ^ r : ℕ) : ℂ) * ((L : ℂ) * jet r w a D) := by
    simp only [jet, Nat.cast_mul, Nat.cast_pow, div_pow]
    field_simp
  rw [e]
  exact (isIntegral_natCast _).mul h

theorem clear_all (hw : 0 < w)
    (h : Clears (jet r w a) X L) : Clears a X (L * (Nat.lcmUpto X) ^ r) := by
  refine ⟨Nat.mul_pos h.1 (pow_pos (Nat.lcmUpto_pos _) _), fun n hn => ?_⟩
  have hd : n ∣ Nat.lcmUpto X := dvd_lcm (f := id) hn
  obtain ⟨m, hm⟩ := Nat.mul_dvd_mul_left L (pow_dvd_pow_of_dvd hd r)
  rw [hm, Nat.cast_mul, mul_comm _ (m : ℂ), mul_assoc]
  exact (isIntegral_natCast _).mul (clear_individual hw (h.2 n hn))

theorem log_upper (hw : 0 < w) (h : Clears (jet r w a) X L) :
    log (least a X) ≤ log L + r * ((log 4 + 4) * X) := by
  obtain ⟨hm,hu⟩ := minimal (clear_all hw h)
  have hL : (L : ℝ) ≠ 0 := by exact_mod_cast h.1.ne'
  have hp : 0 < (least a X : ℝ) := by exact_mod_cast hm.1
  refine (log_le_log hp (Nat.cast_le.mpr hu)).trans ?_
  rw [Nat.cast_mul, Nat.cast_pow, log_mul hL (by have := Nat.lcmUpto_pos X; positivity),
    log_pow, ← psi_eq_log_lcmUpto]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (psi_le_const_mul_self (by positivity))
    (Nat.cast_nonneg _))

/-- Negative Fourier coefficients are indexed by their absolute values. Only
finitely many are nonzero. Zero is excluded from the first primitive. -/
def ClearsFull (neg pos : ℕ → ℂ) (X D : ℕ) :=
  Clears pos X D ∧ ∀ i : ℕ, 0 < i → IsIntegral ℤ ((D : ℂ) * neg i)

theorem with_poles {neg : ℕ → ℂ} {B : ℕ} (hB : 0 < B)
    (hp : ∀ i : ℕ, 0 < i → IsIntegral ℤ ((B : ℂ) * neg i))
    (h : Clears a X D) : ClearsFull neg a X (B * D) := by
  refine ⟨⟨Nat.mul_pos hB h.1, fun n hn => ?_⟩, fun i hi => ?_⟩
  · rw [Nat.cast_mul, mul_assoc]
    exact (isIntegral_natCast _).mul (h.2 n hn)
  · rw [Nat.cast_mul, mul_comm (B : ℂ), mul_assoc]
    exact (isIntegral_natCast _).mul (hp i hi)

/-- Transfer from the lower bound for the first primitive, with all indices
accounted for, to the denominator of the positive Fourier coefficients. -/
theorem growth {neg : ℕ → ℂ} {B : ℕ} {δ : ℝ}
    (hw : 0 < w) (hB : 0 < B)
    (hp : ∀ i : ℕ, 0 < i → IsIntegral ℤ ((B : ℂ) * neg i))
    (hL : ∀ X, Clears (jet (r + 1) w a) X L)
    (hδ : 0 < δ)
    (hJ : ∀ᶠ X : ℕ in atTop, ∀ D, ClearsFull neg (jet r w a) X D → δ * X ≤ log D) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ X : ℕ in atTop, c * X ≤ log (least a X) ∧ log (least a X) ≤ C * X := by
  let T := B * w ^ r
  have hT : 0 < T := Nat.mul_pos hB (pow_pos hw _)
  refine ⟨δ / 2, log L + ((r + 1 : ℕ) : ℝ) * (log 4 + 4), by positivity, ?_, ?_⟩
  · have := log_natCast_nonneg L
    have : 0 < log 4 := log_pos (by norm_num)
    positivity
  filter_upwards [hJ, eventually_ge_atTop 1, eventually_ge_atTop ⌈log T / (δ / 2)⌉₊]
    with X hj hx hx'
  have hA := (minimal (clear_all hw (hL X))).1
  constructor
  · have h := hj _ (with_poles hB hp (clears_jet hA hw r))
    rw [← mul_assoc, Nat.cast_mul, log_mul (by exact_mod_cast hT.ne')
      (by exact_mod_cast hA.1.ne')] at h
    have hb : log T ≤ X * (δ / 2) :=
      (div_le_iff₀ (by positivity : 0 < δ / 2)).mp
        ((Nat.le_ceil _).trans (Nat.cast_le.mpr hx'))
    unfold T at hb
    linarith
  · refine (log_upper hw (hL X)).trans ?_
    rw [add_mul (log (L : ℝ)), mul_assoc]
    exact add_le_add (le_mul_of_one_le_right (log_natCast_nonneg L) (by exact_mod_cast hx)) le_rfl

end Denom

end MockCoefficients
