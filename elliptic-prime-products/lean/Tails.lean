module

public import Translation
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section
noncomputable section
namespace PrimeBands
open MeasureTheory Real Filter Set

/-- Height in the scale on which the exceptional measure decays exponentially. -/
def rootHeight (Z : ℝ → ℝ) (t : ℝ) := √(π * |Z t|)

def Decay (Z : ℝ → ℝ) (B : ℝ) : Prop :=
  ∀ Y ≥ (2:ℝ), ∀ w > (0:ℝ),
    volume.restrict (Ioc Y (Y+1)) {t | w ≤ rootHeight Z t} ≤ ENNReal.ofReal (exp (B-w))

theorem root_sq (Z : ℝ → ℝ) (t : ℝ) : rootHeight Z t ^ 2 = π*|Z t| :=
  sq_sqrt (by positivity)

/-- Exceptional measure in Theorem 10. R is the logarithm of the height of
truncation, so the reciprocal ordinate sum has leading term R²/π. -/
theorem exceptional_measure {Z U : ℝ → ℝ} {H K A : ℝ}
    (hh : 0 ≤ H) (hk : 0 ≤ K) (ha : 0 ≤ A)
    (hz : ∀ᵐ y : ℝ, 2 ≤ y → |Z y - U y| ≤ K/y)
    (trunc : ∀ R ≥ (1:ℝ), ∃ V : ℝ → ℝ,
      (∀ y, |V y| ≤ R^2/π + H*R) ∧ UnitBound (fun t => U t - V t) (A*R^2 / exp R)) :
    Decay Z (π*(H+K+2)+1+A) := by
  intro Y hY w hw
  let c := π*(H+K+2)
  let R := w-c
  by_cases hr : R < 1
  · refine le_trans (measure_mono (subset_univ _)) ?_
    rw [Measure.restrict_apply' measurableSet_Ioc, univ_inter, volume_Ioc]
    apply ENNReal.ofReal_le_ofReal
    change Y+1-Y ≤ exp (c+1+A-w)
    linarith [add_one_le_exp (c+1+A-w), show w-c < 1 from hr]
  have hR : 1 ≤ R := le_of_not_gt hr
  have hrp : 0 < R := by linarith
  obtain ⟨V,hV,htr⟩ := trunc R hR
  obtain ⟨hint,hint'⟩ := htr Y (Y+1) (by linarith)
  have hmain : R^2/π + H*R + K + R ≤ w^2/π := by
    rw [show w = R+c by unfold R; ring]
    have hh' : H*R + K + R ≤ 2*R*(H+K+2) := by nlinarith
    have hc : π*(H*R + K + R) ≤ 2*R*c := by
      unfold c
      nlinarith [mul_le_mul_of_nonneg_left hh' pi_pos.le]
    have hp := pi_pos
    field_simp
    nlinarith [sq_nonneg c]
  have incl : {t | w ≤ rootHeight Z t} ≤ᵐ[volume.restrict (Ioc Y (Y+1))]
      {t | 1 ≤ (R^2)⁻¹*(U t - V t)^2} := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae hz] with t ht ht'
    intro hw'
    have ht2 : 2 ≤ t := hY.trans ht.1.le
    have e : |Z t - U t| ≤ K := (ht' ht2).trans
      (div_le_self hk (by linarith))
    have z : w^2/π ≤ |Z t| := by
      rw [div_le_iff₀ pi_pos, mul_comm, ← root_sq]
      exact pow_le_pow_left₀ hw.le hw' 2
    have hlarge : R ≤ |U t - V t| := by
      have hh' : |Z t| ≤ |Z t - U t| + (|U t - V t| + |V t|) := by
        calc
          _ = |(Z t - U t) + (U t - V t + V t)| := by ring_nf
          _ ≤ _ := (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
      linarith [hV t]
    change 1 ≤ (R^2)⁻¹*(U t - V t)^2
    rw [le_inv_mul_iff₀ (by positivity : 0 < R^2), mul_one, ← sq_abs (U t - V t)]
    exact pow_le_pow_left₀ hrp.le hlarge 2
  refine (measure_mono_ae incl).trans ?_
  refine ((hint.const_mul (R^2)⁻¹).measure_le_integral
    (Eventually.of_forall fun _ => by dsimp; positivity) (fun _ h => h)).trans ?_
  rw [integral_const_mul]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (R^2)⁻¹*(A*R^2 / exp R) := by gcongr
    _ = A / exp R := by field_simp
    _ ≤ exp (1+A) / exp R := by gcongr; linarith [add_one_le_exp (1+A)]
    _ = _ := by rw [← exp_sub]; unfold R c; congr 1; ring

/-- Escape from an exceptional set of measure less than the persistence
interval gives a pointwise bound, even at discontinuities of the product. -/
theorem root_height_bound {Z : ℝ → ℝ} {B C y : ℝ}
    (h : Decay Z B) (hb : 0 ≤ B) (hc : 0 ≤ C) (hy : 2 ≤ y)
    (hp : ∀ t ∈ Ioc y (y + exp (-y/2)), |Z y| ≤ |Z t| + C*y) :
    rootHeight Z y ≤ y/2 + (B+1+π*C) := by
  let w := y/2 + B + 1
  have hw : 0 < w := by unfold w; linarith
  have hx := h y hy w hw
  have small : exp (B-w) < exp (-y/2) := exp_lt_exp.mpr (by unfold w; linarith)
  have pt : ∃ t ∈ Ioc y (y+exp (-y/2)), rootHeight Z t < w := by
    by_contra! hn
    have sub : Ioc y (y+exp (-y/2)) ⊆ {t | w ≤ rootHeight Z t} ∩ Ioc y (y+1) := by
      intro t ht
      exact ⟨hn t ht,ht.1,ht.2.trans (by gcongr; rw [exp_le_one_iff]; linarith)⟩
    rw [Measure.restrict_apply' measurableSet_Ioc] at hx
    have hu := (measure_mono sub (μ := volume)).trans hx
    rw [volume_Ioc, add_sub_cancel_left] at hu
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr small |>.not_ge hu
  obtain ⟨t,ht,hsmall⟩ := pt
  have hsq := pow_le_pow_left₀ (show 0 ≤ rootHeight Z t from sqrt_nonneg _) hsmall.le 2
  rw [root_sq] at hsq
  have h1 := mul_le_mul_of_nonneg_left (hp t ht) pi_pos.le
  have h2 := mul_le_mul_of_nonneg_left (show y ≤ 2*w by unfold w; linarith)
    (by positivity : 0 ≤ π*C)
  rw [show y/2 + (B+1+π*C) = w + π*C by unfold w; ring]
  apply sqrt_le_iff.mpr
  exact ⟨by positivity,by nlinarith [sq_nonneg (π*C)]⟩

/-- Integrate the exponential tail with the layer cake identity. -/
theorem exponential_moment {Z : ℝ → ℝ} {B a Y : ℝ} (hm : Measurable Z)
    (h : Decay Z B) (ha : 0 < a) (ha' : a < 1) (hy : 2 ≤ Y) :
    IntegrableOn (fun t => exp (a * rootHeight Z t)) (Ioc Y (Y+1)) ∧
    (∫ t in Ioc Y (Y+1), exp (a * rootHeight Z t)) ≤
      1 + a * exp B / (1-a) := by
  let μ := volume.restrict (Ioc Y (Y+1))
  let f := rootHeight Z
  let g := fun x => a * exp (a*x)
  have hf : 0 ≤ᵐ[μ] f := Eventually.of_forall fun _ => sqrt_nonneg _
  have fm : Measurable f := by unfold f rootHeight; fun_prop
  have gc : Continuous g := by unfold g; fun_prop
  have layer := lintegral_comp_eq_lintegral_meas_le_mul (g := g) μ hf fm.aemeasurable
    (fun _ _ => gc.intervalIntegrable _ _)
    (Eventually.of_forall fun _ => by dsimp [g]; positivity)
  have eq (x : ℝ) : (∫ t in (0:ℝ)..f x, g t) = exp (a*f x)-1 := by
    unfold g
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left _ ha.ne',
      smul_eq_mul,integral_exp,mul_zero,exp_zero]
    field_simp
  let k := fun t => (a * exp B) * exp ((a-1)*t)
  have hk : IntegrableOn k (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (sub_neg.mpr ha') 0).const_mul _
  have lo : (∫⁻ x, ENNReal.ofReal (exp (a*f x)-1) ∂μ) ≤
      ENNReal.ofReal (a * exp B / (1-a)) := by
    simp_rw [eq] at layer
    rw [layer]
    have hk' : (∫ t in Ioi (0:ℝ), k t) = a * exp B / (1-a) := by
      unfold k
      rw [integral_const_mul,integral_exp_mul_Ioi (sub_neg.mpr ha'),mul_zero,exp_zero]
      rw [show a-1 = -(1-a) by ring,neg_div_neg_eq]
      ring
    rw [← hk', ofReal_integral_eq_lintegral_ofReal hk
      (Eventually.of_forall fun _ => by dsimp [k]; positivity)]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    refine (mul_le_mul_left (h Y hy t ht) _).trans ?_
    rw [← ENNReal.ofReal_mul (exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    dsimp [g,k]
    rw [show B-t = B + -t by ring,exp_add,show (a-1)*t = a*t + -t by ring,exp_add]
    exact le_of_eq (by ring)
  have hn : 0 ≤ᵐ[μ] fun x => exp (a*f x)-1 :=
    hf.mono fun _ hx => sub_nonneg.mpr (one_le_exp (mul_nonneg ha.le hx))
  have hi : Integrable (fun x => exp (a*f x)-1) μ :=
    ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal hn).mpr (lo.trans_lt ENNReal.ofReal_lt_top)⟩
  have ho : Integrable (fun _ => (1:ℝ)) μ := integrableOn_const measure_Ioc_lt_top.ne
  have he : (fun x => exp (a * rootHeight Z x)) =
      fun x => 1 + (exp (a*f x)-1) := by ext x; unfold f; ring
  rw [he]
  refine ⟨ho.add hi, ?_⟩
  rw [integral_add ho hi, setIntegral_const, volume_real_Ioc_of_le (by linarith),
    add_sub_cancel_left, smul_eq_mul,one_mul]
  apply add_le_add_right
  rw [integral_eq_lintegral_of_nonneg_ae hn hi.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by have := sub_pos.mpr ha'; positivity) lo

/-- The real Taylor estimate used below holds without a smallness restriction. -/
theorem exp_errors (x : ℝ) :
    |exp x-1| ≤ |x| * exp |x| ∧ |exp x-1-x| ≤ |x|^2 * exp |x| := by
  have hx : exp x - 1 ≤ x * exp x := by
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-x)) (exp_pos x).le
    rw [exp_neg,inv_mul_cancel₀ (exp_pos x).ne'] at h
    linarith
  have hu : |exp x-1| ≤ |x| * exp |x| := by
    rw [abs_le']
    constructor
    · exact hx.trans ((le_abs_self _).trans (by rw [abs_mul,abs_of_pos (exp_pos _)]; gcongr; exact le_abs_self _))
    · have h1 := one_le_exp (abs_nonneg x)
      nlinarith [add_one_le_exp x, neg_le_abs x, abs_nonneg x]
  refine ⟨hu,?_⟩
  rw [abs_of_nonneg (by linarith [add_one_le_exp x] : 0 ≤ exp x-1-x)]
  calc
    _ ≤ x*(exp x-1) := by linarith
    _ ≤ |x*(exp x-1)| := le_abs_self _
    _ ≤ _ := by rw [abs_mul,sq,mul_assoc]; gcongr

end PrimeBands
