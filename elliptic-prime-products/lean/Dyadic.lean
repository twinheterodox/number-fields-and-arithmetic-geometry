module

public import Moments
public import Mathlib.MeasureTheory.Function.JacobianOneDim

@[expose] public section
noncomputable section
namespace PrimeBands
open MeasureTheory Real Filter Set

def dyad (X : ℝ) := Ioc (log X) (log (2*X))

theorem exp_substitution (f : ℝ → ℝ) {X : ℝ} (hx : 0 < X) :
    (IntegrableOn f (Ioc X (2*X)) ↔ IntegrableOn (fun t => exp t * f (exp t)) (dyad X)) ∧
    (∫ x in Ioc X (2*X), f x) = ∫ t in dyad X, exp t * f (exp t) := by
  have im : exp '' dyad X = Ioc X (2*X) := by
    unfold dyad
    rw [continuous_exp.image_Ioc_of_strictMono exp_strictMono,exp_log hx,exp_log (by positivity)]
  have hd : ∀ x ∈ dyad X, HasDerivWithinAt exp (exp x) (dyad X) x :=
    fun x _ => (hasDerivAt_exp x).hasDerivWithinAt
  rw [← im]
  constructor
  · simpa only [dyad,abs_of_pos (exp_pos _),smul_eq_mul] using
      integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioc hd
        exp_strictMono.injective.injOn f
  · simpa only [dyad,abs_of_pos (exp_pos _),smul_eq_mul] using
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc hd exp_strictMono.injective.injOn f

theorem dyad_sub {X : ℝ} (hx : 0 < X) : dyad X ⊆ Ioc (log X) (log X + 1) := by
  refine Ioc_subset_Ioc le_rfl ?_
  rw [log_mul (by norm_num) hx.ne']
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

/-- Integrate a signed or unsigned function using a nonnegative majorant on
the logarithmic interval. -/
theorem dyad_transfer {f g : ℝ → ℝ} {X D K : ℝ} (hx : 0 < X)
    (hf : Measurable f) (hd : 0 ≤ D)
    (hgi : IntegrableOn g (Ioc (log X) (log X+1))) (hg : ∀ y, 0 ≤ g y)
    (hgk : (∫ y in Ioc (log X) (log X+1), g y) ≤ K)
    (hpt : ∀ᵐ y ∂volume.restrict (dyad X), |f (exp y)| ≤ D * g y) :
    IntegrableOn f (Ioc X (2*X)) ∧ |(∫ x in Ioc X (2*X), f x)| ≤ 2*X*D*K := by
  have he := exp_substitution f hx
  rw [he.1,he.2]
  have sub := dyad_sub hx
  have hsub := hgi.mono_set sub
  have hi := hsub.const_mul (2*X*D)
  have hb : ∀ᵐ y ∂volume.restrict (dyad X), ‖exp y * f (exp y)‖ ≤ (2*X*D)*g y := by
    filter_upwards [hpt,ae_restrict_mem (s := dyad X) measurableSet_Ioc] with y hy hy'
    have hu' : exp y ≤ 2*X := (le_log_iff_exp_le (by positivity)).mp hy'.2
    rw [norm_eq_abs,abs_mul,abs_of_pos (exp_pos _),mul_assoc]
    exact mul_le_mul hu' hy (abs_nonneg _) (by positivity)
  refine ⟨hi.mono' (Measurable.aestronglyMeasurable (by fun_prop)) hb,?_⟩
  rw [← norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hi' : IntegrableOn (fun y => exp y * f (exp y)) (dyad X) :=
    hi.mono' (Measurable.aestronglyMeasurable (by fun_prop)) hb
  refine (integral_mono_ae hi'.norm hi hb).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left ((setIntegral_mono_set hgi (Eventually.of_forall hg)
    (Eventually.of_forall sub)).trans hgk) (by positivity)

theorem signed_eq {R : ℝ → ℝ} {y : ℝ} (b : Bool) (hy : 0 < y)
    (h : 0 < R (exp y)) :
    signedRatio R b (exp y) - 1 = fluctuate (fun t => t*log (R (exp t))) b y := by
  cases b <;> simp [signedRatio,fluctuate,orient,neg_div,exp_neg,hy.ne',exp_log h]

/-- The first estimate of Theorem 10 for both signs. -/
theorem dyadic_moment {R : ℝ → ℝ} {B C s : ℝ}
    (hm : Measurable R) (hpos : ∀ x > 1, 0 < R x)
    (hdec : Decay (fun y => y*log (R (exp y))) B) (hc : 0 ≤ C)
    (hheight : ∀ᶠ y : ℝ in atTop, rootHeight (fun t => t*log (R (exp t))) y ≤ y/2+C)
    (hs : 1 ≤ s) (hs' : s < 2*π) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop, ∀ b : Bool,
      IntegrableOn (fun x => |signedRatio R b x-1| ^ s) (Ioc X (2*X)) ∧
      ((∫ x in Ioc X (2*X), |signedRatio R b x-1| ^ s) / X) ^ (1/s) ≤ K / log X := by
  let Z := fun t => t * log (R (exp t))
  have hz : Measurable Z := by unfold Z; fun_prop
  obtain ⟨K,hk,hK⟩ := major_moment hz hdec hc hheight hs hs'
  have sp : 0 < s := by linarith
  refine ⟨(2*K)^(1/s),by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 1,tendsto_log_atTop.eventually hK] with X hx h
  intro b
  have hx' : 0 < X := by linarith
  have hl := log_pos hx
  let f := fun x => |signedRatio R b x-1| ^ s
  have hf : Measurable f := by cases b <;> simp only [f,signedRatio, ↓reduceIte,Bool.false_eq_true] <;> fun_prop
  have hb : ∀ᵐ y ∂volume.restrict (dyad X), |f (exp y)| ≤
      ((log X)^s)⁻¹ * major Z y ^ s := by
    filter_upwards [ae_restrict_mem (s := dyad X) measurableSet_Ioc] with y hy
    have hy' := hl.trans hy.1
    unfold f
    rw [abs_of_nonneg (by positivity : 0 ≤ |signedRatio R b (exp y)-1| ^ s),
      signed_eq b hy' (hpos _ (one_lt_exp_iff.mpr hy')), inv_mul_eq_div,
      ← div_rpow (by unfold major; positivity) hl.le]
    refine rpow_le_rpow (abs_nonneg _) ((major_controls Z b hy').1.trans ?_) sp.le
    exact div_le_div_of_nonneg_left (by unfold major; positivity) hl hy.1.le
  obtain ⟨hi,hu⟩ := dyad_transfer hx' hf (by positivity : 0 ≤ ((log X)^s)⁻¹) h.1
    (fun _ => by unfold major; positivity) h.2 hb
  have hn : 0 ≤ (∫ x in Ioc X (2*X), f x) := integral_nonneg fun _ => by unfold f; positivity
  refine ⟨hi,?_⟩
  rw [abs_of_nonneg hn] at hu
  have hu' : (∫ x in Ioc X (2*X), f x) / X ≤ (2*K)/(log X)^s := by
    apply (div_le_iff₀ hx').mpr
    exact hu.trans (le_of_eq (by ring))
  refine (rpow_le_rpow (div_nonneg hn hx'.le) hu' (by positivity : 0 ≤ 1/s)).trans ?_
  rw [div_rpow (by positivity) (by positivity),one_div,rpow_rpow_inv hl.le sp.ne']

end PrimeBands
