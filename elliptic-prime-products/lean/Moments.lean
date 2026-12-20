module

public import Tails

@[expose] public section
noncomputable section
namespace PrimeBands
open MeasureTheory Real Filter Set

/-- Keeping the additive constant after taking the square root avoids a
loss in the critical exponent. -/
private theorem height_exponent {Z : ℝ → ℝ} {C y : ℝ} (hc : 0 ≤ C)
    (hy : 1 ≤ y) (h : rootHeight Z y ≤ y/2+C) :
    |Z y| / y ≤ rootHeight Z y / (2*π) + C*(1/2+C)/π := by
  have hp := pi_pos
  have h0 : 0 < y := by linarith
  have h' : rootHeight Z y ≤ (1/2+C)*y := by nlinarith
  have hn : 0 ≤ rootHeight Z y := sqrt_nonneg _
  field_simp
  nlinarith [root_sq Z y,mul_le_mul_of_nonneg_left h hn,mul_le_mul_of_nonneg_left h' hc]

def major (Z : ℝ → ℝ) (y : ℝ) :=
  (|Z y|+|Z y|^2) * exp (|Z y| / y)

private theorem major_bound {Z : ℝ → ℝ} {C y u : ℝ} (hu : 0 < u) (hc : 0 ≤ C)
    (hy : 1 ≤ y) (h : rootHeight Z y ≤ y/2+C) :
    major Z y ≤ ((1/(π*u^2)+(1/(π*u^2))^2)*exp (C*(1/2+C)/π)) *
      exp ((4*u+1/(2*π))*rootHeight Z y) := by
  let F := rootHeight Z y
  let J := 1/(π*u^2)
  have hj : 0 ≤ J := by unfold J; positivity
  have hf : 0 ≤ F := sqrt_nonneg _
  have hl : |Z y| ≤ J * exp (2*u*F) := by
    have hz := pow_le_pow_left₀ (mul_nonneg hu.le hf)
      (by linarith [add_one_le_exp (u*F)] : u*F ≤ exp (u*F)) 2
    rw [show 2*u*F = u*F+u*F by ring,exp_add,← sq]
    unfold J
    have hp := pi_pos
    field_simp
    rw [mul_pow,show F^2 = π*|Z y| from root_sq _ _] at hz
    linarith
  have hpol : |Z y|+|Z y|^2 ≤ (J+J^2)*exp (4*u*F) := by
    rw [add_mul]
    refine add_le_add (hl.trans ?_) ((pow_le_pow_left₀ (abs_nonneg _) hl 2).trans ?_)
    · gcongr; nlinarith
    · rw [mul_pow,show 4*u*F = 2*u*F+2*u*F by ring,exp_add,sq (exp _)]
  have hx := exp_le_exp.mpr (height_exponent hc hy h)
  apply (mul_le_mul hpol hx (exp_pos _).le (by positivity)).trans
  change (J+J^2)*exp (4*u*F)*exp (F/(2*π)+C*(1/2+C)/π) ≤
    (J+J^2)*exp (C*(1/2+C)/π)*exp ((4*u+1/(2*π))*F)
  rw [mul_assoc (J+J^2),← exp_add,mul_assoc (J+J^2),← exp_add]
  exact le_of_eq (by congr 2; ring)

/-- A uniform majorant for both signs of the product and the Taylor
remainders. The strictly positive slack is available for every s < 2π. -/
theorem major_moment {Z : ℝ → ℝ} {B C s : ℝ} (hm : Measurable Z)
    (hdec : Decay Z B) (hc : 0 ≤ C)
    (hheight : ∀ᶠ y : ℝ in atTop, rootHeight Z y ≤ y/2+C)
    (hs : 1 ≤ s) (hs' : s < 2*π) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ Y : ℝ in atTop,
      IntegrableOn (fun y => major Z y ^ s) (Ioc Y (Y+1)) ∧
      (∫ y in Ioc Y (Y+1), major Z y ^ s) ≤ K := by
  have hp := pi_pos
  have sp : 0 < s := by linarith
  let u := (1/s - 1/(2*π))/8
  have hu : 0 < u := div_pos (sub_pos.mpr (one_div_lt_one_div_of_lt sp hs')) (by norm_num)
  let a := (4*u+1/(2*π))*s
  have ha : 0 < a := by unfold a; positivity
  have ha' : a < 1 := by
    rw [show a = (1+s/(2*π))/2 by unfold a u; field_simp; ring]
    linarith [(div_lt_one (by positivity : 0 < 2*π)).mpr hs']
  let D := (1/(π*u^2)+(1/(π*u^2))^2)*exp (C*(1/2+C)/π)
  have hd : 0 < D := by unfold D; positivity
  have hz := sub_pos.mpr ha'
  refine ⟨D^s * (1 + a*exp B/(1-a)), by positivity, ?_⟩
  obtain ⟨Y₀,hY₀⟩ := eventually_atTop.1 hheight
  filter_upwards [eventually_ge_atTop Y₀,eventually_ge_atTop 2] with Y hY hy
  obtain ⟨hi,hj⟩ := exponential_moment hm hdec ha ha' hy
  have hle : ∀ᵐ y ∂volume.restrict (Ioc Y (Y+1)),
      major Z y ^ s ≤ D^s * exp (a*rootHeight Z y) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y h
    have hmaj : 0 ≤ major Z y := by unfold major; positivity
    refine (rpow_le_rpow hmaj (major_bound hu hc (by linarith [h.1])
      (hY₀ y (hY.trans h.1.le))) sp.le).trans ?_
    rw [mul_rpow hd.le (exp_pos _).le,← exp_mul]
    exact le_of_eq (by unfold a D; congr 2; ring)
  have hmi : IntegrableOn (fun y => major Z y ^ s) (Ioc Y (Y+1)) := by
    apply (hi.const_mul (D^s)).mono_nonneg _ _ hle
    · apply Measurable.aestronglyMeasurable; unfold major; fun_prop
    · exact Eventually.of_forall fun _ => by dsimp [major]; positivity
  refine ⟨hmi,(integral_mono_ae hmi (hi.const_mul (D^s)) hle).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hj (by positivity)

def fluctuate (Z : ℝ → ℝ) (b : Bool) (y : ℝ) :=
  exp (orient b (Z y) / y) - 1

theorem major_controls (Z : ℝ → ℝ) (b : Bool) {y : ℝ} (hy : 0 < y) :
    |fluctuate Z b y| ≤ major Z y / y ∧
    |fluctuate Z b y - orient b (Z y) / y| ≤ major Z y / y^2 := by
  obtain ⟨h1,h2⟩ := exp_errors (orient b (Z y) / y)
  have he : |orient b (Z y)| = |Z y| := by cases b <;> simp [orient]
  rw [abs_div,he,abs_of_pos hy] at h1 h2
  unfold fluctuate major
  constructor
  · refine h1.trans ?_
    rw [div_mul_eq_mul_div]
    gcongr; linarith [sq_nonneg |Z y|]
  · refine h2.trans ?_
    rw [div_pow,div_mul_eq_mul_div]
    gcongr; linarith [abs_nonneg (Z y)]

end PrimeBands
