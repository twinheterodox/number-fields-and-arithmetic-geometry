module

public import Dyadic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section
noncomputable section
namespace PrimeBands
open MeasureTheory Real Filter Set

private theorem primitive_deriv {γ : ℝ} (hg : 0 < γ) (y : ℝ) :
    HasDerivAt (fun t => exp t * primitive γ t) (exp y * wave γ y) y := by
  have hd := (hasDerivAt_id' y).const_mul γ
  have hd' := (((hd.sin.div_const γ).sub hd.cos).const_mul 2).div_const (1+γ^2)
  unfold primitive wave
  convert (hasDerivAt_exp y).mul hd' using 1
  dsimp
  field_simp
  ring

theorem wave_integral {γ X : ℝ} (hg : 0 < γ) (hx : 0 < X) :
    (∫ y in dyad X, exp y * wave γ y) = X * harmonic γ (log X) := by
  have hle := log_le_log hx (by linarith : X ≤ 2*X)
  have hc : Continuous (fun t => exp t * wave γ t) := by unfold wave; fun_prop
  rw [dyad,← intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => primitive_deriv hg t) (hc.intervalIntegrable _ _)]
  rw [exp_log hx,exp_log (by positivity : 0 < 2*X),log_mul (by norm_num) hx.ne',
    add_comm (log 2),harmonic]
  ring

private theorem primitive_abs {γ : ℝ} (h : 0 < γ) (y : ℝ) :
    |primitive γ y| ≤ 4 * (1 / γ^2) := by
  rw [primitive, abs_div,abs_mul,abs_of_pos (by positivity : 0 < 1 + γ^2),
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have h1 := abs_sub (sin (γ*y)/γ) (cos (γ*y))
  rw [abs_div,abs_of_pos h] at h1
  have h2 := div_le_div_of_nonneg_right (abs_sin_le_one (γ*y)) h.le
  calc
    _ ≤ 2 * (1/γ + 1) / (1+γ^2) := by gcongr; linarith [abs_cos_le_one (γ*y)]
    _ ≤ _ := by field_simp; nlinarith [sq_nonneg (γ-1)]

private theorem sum_primitive {γ : ℕ → ℝ} (hg : ∀ i, 0 < γ i)
    (hs : Summable fun i => 1 / (γ i)^2) (y : ℝ) :
    Summable fun i => primitive (γ i) y :=
  Summable.of_norm_bounded (hs.mul_left 4)
    fun i => by rw [norm_eq_abs]; exact primitive_abs (hg i) y

theorem harmonic_summable {γ : ℕ → ℝ} (hg : ∀ i, 0 < γ i)
    (hs : Summable fun i => 1 / (γ i)^2) (y : ℝ) :
    Summable fun i => |harmonic (γ i) y| :=
  (((sum_primitive hg hs (y+log 2)).mul_left 2).sub (sum_primitive hg hs y)).abs

private theorem dilate_constant {G : ℝ → ℝ} {L B c : ℝ}
    (h : ∀ x, 2*G (x+L)-G x = c) (hb : ∀ x, |G x| ≤ B) : ∀ x, G x = c := by
  intro x
  by_contra hx
  have hp := abs_pos.mpr (sub_ne_zero.mpr hx)
  obtain ⟨n,hn⟩ := exists_nat_gt ((B+|c|) / |G x-c|)
  have large (m : ℕ) : ∃ t, (m+1:ℝ) * |G x-c| ≤ |G t-c| := by
    induction m with
    | zero => exact ⟨x, by simp⟩
    | succ m ih =>
      obtain ⟨t,ht⟩ := ih
      refine ⟨t-L, ?_⟩
      have e := h (t-L)
      rw [sub_add_cancel] at e
      rw [show G (t-L)-c = 2*(G t-c) by linarith, abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
  obtain ⟨t,ht⟩ := large n
  linarith [(div_lt_iff₀ hp).mp hn,abs_sub (G t) c,hb t]

/-- Nonconstancy without a separation assumption. In the even part of
the primitive every cosine has the same sign, counting multiplicities. -/
theorem correction_nonconstant {γ : ℕ → ℝ} (hg : ∀ i, 0 < γ i)
    (hs : Summable fun i => 1 / (γ i)^2) : ¬ ∃ c, ∀ y, correction γ y = c := by
  rintro ⟨c,hc⟩
  let G := fun x => ∑' i, primitive (γ i) x
  have h := sum_primitive hg hs
  have eq (x) : 2*G (x+log 2)-G x = c := by
    rw [← hc x,correction]
    unfold harmonic G
    rw [((h _).mul_left 2).tsum_sub (h x), (h _).tsum_mul_left]
  have hb (x) : |G x| ≤ ∑' i, 4 * (1 / (γ i)^2) := by
    unfold G
    rw [← norm_eq_abs]
    refine (norm_tsum_le_tsum_norm (h x).norm).trans ?_
    exact (h x).norm.tsum_le_tsum (fun i => by rw [norm_eq_abs]; exact primitive_abs (hg i) x)
      (hs.mul_left 4)
  have he := dilate_constant eq hb
  let y := π / γ 0
  have lt : (∑' i, (primitive (γ i) 0 + primitive (γ i) 0)) <
      (∑' i, (primitive (γ i) y + primitive (γ i) (-y))) := by
    refine ((h 0).add (h 0)).tsum_lt_tsum (i := 0) ?_ ?_ ((h y).add (h (-y)))
    · intro i
      simp only [primitive,mul_zero,sin_zero,cos_zero,zero_div,mul_neg,sin_neg,cos_neg]
      rw [neg_div]
      rw [← add_div,← add_div]
      exact div_le_div_of_nonneg_right (by linarith [cos_le_one (γ i*y)]) (by positivity)
    · have h0 := hg 0
      have hy : γ 0*y = π := by unfold y; field_simp
      simp only [primitive,mul_zero,sin_zero,cos_zero,zero_div,mul_neg,sin_neg,cos_neg,hy,
        cos_pi,sin_pi,neg_zero]
      rw [← add_div,← add_div]
      exact div_lt_div_of_pos_right (by norm_num) (by positivity)
  rw [(h 0).tsum_add (h 0),(h y).tsum_add (h (-y))] at lt
  change G 0 + G 0 < G y + G (-y) at lt
  simp [he] at lt

end PrimeBands
