module

public import Applications
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.PSeries

@[expose] public section
noncomputable section
namespace PrimeBands
open Real MeasureTheory Filter Set
open scoped Topology

theorem gammaSum_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt gammaSum (-log (1-exp (-t))) t := by
  let d := fun (n : ℕ) (x : ℝ) => exp (-x)^(n+1)/(n+1:ℝ)
  have hd (n : ℕ) (y : ℝ) (_ : y ∈ Ioi (t/2)) : HasDerivAt (gammaTerm n) (d n y) y := by
    have h := (((((hasDerivAt_id' y).neg.exp).pow (n+1)).const_sub 1).div_const ((n+1:ℝ)^2))
    convert h using 1
    · ext x; rfl
    simp only [d, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Pi.neg_apply, pow_succ]
    field_simp
  have hsum (x : ℝ) (hx : 0 < x) :=
    hasSum_pow_div_log_of_abs_lt_one (x := exp (-x))
      (by rw [abs_of_pos (exp_pos _), exp_lt_one_iff]; linarith)
  have hg : Summable fun n => gammaTerm n t := by
    refine Summable.of_nonneg_of_le (f := fun n : ℕ => 1 / ((n:ℝ)+1)^2) ?_ ?_ ?_
    · intro n
      exact div_nonneg (sub_nonneg.mpr (pow_le_one₀ (exp_pos _).le
        (exp_le_one_iff.mpr (by linarith)))) (sq_nonneg _)
    · intro n
      exact div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (sq_nonneg _)
    · simpa only [Nat.cast_add, Nat.cast_one] using
        (summable_nat_add_iff 1).mpr (summable_one_div_nat_pow.mpr (show 1 < 2 by decide))
  have hb (n : ℕ) (y : ℝ) (hy : y ∈ Ioi (t/2)) :
      ‖d n y‖ ≤ exp (-(t/2))^(n+1)/(n+1:ℝ) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold d; positivity : 0 ≤ d n y)]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (exp_pos _).le
      (exp_le_exp.mpr (neg_le_neg (le_of_lt hy))) _) (by positivity)
  have h := hasDerivAt_tsum_of_isPreconnected (hsum (t/2) (by linarith)).summable
    isOpen_Ioi isPreconnected_Ioi hd hb (show t ∈ Ioi (t/2) from half_lt_self ht) hg
    (show t ∈ Ioi (t/2) from half_lt_self ht)
  change HasDerivAt gammaSum (∑' n : ℕ, exp (-t)^(n+1)/(n+1:ℝ)) t at h
  rwa [(hsum t ht).tsum_eq] at h

theorem ae_floor_exp :
    ∀ᵐ t : ℝ, ∀ᶠ x in 𝓝 t, ⌊exp x⌋₊ = ⌊exp t⌋₊ := by
  have h : ∀ᵐ t : ℝ, t ∉ range (fun n : ℕ => log n) := by
    rw [ae_iff]; simp only [not_not, ofPred_mem_eq]; exact (countable_range (fun n : ℕ => log n)).measure_zero volume
  filter_upwards [h] with t ht
  have hl : (⌊exp t⌋₊:ℝ) < exp t := by
    refine (Nat.floor_le (exp_pos t).le).lt_of_ne fun he => ht ⟨⌊exp t⌋₊,?_⟩
    exact (congrArg log he).trans (log_exp _)
  filter_upwards [continuous_exp.continuousAt.eventually (lt_mem_nhds hl),
    continuous_exp.continuousAt.eventually (gt_mem_nhds (Nat.lt_floor_add_one (exp t)))] with x hx hx'
  exact (Nat.floor_eq_iff (exp_pos x).le).mpr ⟨le_of_lt hx,hx'⟩

theorem ramp_ae (c : ℕ → ℝ) :
    ∀ᵐ t : ℝ, HasDerivAt (ramp c) (steps c ⌊exp t⌋₊) t := by
  filter_upwards [ae_floor_exp] with t ht
  refine (HasDerivAt.fun_sum (A := fun j x => c j * (x - log j))
    (A' := c) (u := Finset.Icc 2 ⌊exp t⌋₊) (x := t) ?_).congr_of_eventuallyEq ?_
  · intro j _
    simpa using (((hasDerivAt_id' t).sub_const (log j)).const_mul (c j))
  · filter_upwards [ht] with x hx
    rw [ramp,hx]

variable {γ c : ℕ → ℝ} {Z : Counts γ} {U : ℝ → ℝ} {r : ℕ} {B : ℝ}

theorem Counts.Series.odd (h : Z.Series U) : ∀ᵐ t : ℝ, U (-t) = -U t := by
  filter_upwards [h.derivative, (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae
    h.derivative] with t h₁ h₂
  have hd := HasDerivAt.comp (h := fun x : ℝ => -x) t h₂ (hasDerivAt_id' t).neg
  have he : integrated γ ∘ (fun x => -x) = integrated γ := by
    ext x
    simp [integrated,cosTerm]
  rw [he,mul_neg_one] at hd
  simpa using congrArg Neg.neg (hd.unique h₁)

theorem IntegratedIdentity.explicit (h : IntegratedIdentity γ c r B) (hu : Z.Series U) :
    ∀ᵐ t : ℝ, 0 < t →
      steps c ⌊exp t⌋₊ = r*t + B + U t + log (1-exp (-t)) := by
  filter_upwards [hu.derivative,ramp_ae c] with t hd hs ht
  have h₁ := (((hasDerivAt_id' t).pow 2).const_mul ((r:ℝ)/2)).add hd
  have h₂ := ((hs.sub ((hasDerivAt_id' t).const_mul B)).add (gammaSum_deriv ht))
  have he := (h₁.congr_of_eventuallyEq (f₁ := fun x => ramp c x - B*x + gammaSum x)
    (by filter_upwards [lt_mem_nhds ht] with x hx; exact (h x hx).symm)).unique h₂
  norm_num at he
  linarith

theorem IntegratedIdentity.signs (h : IntegratedIdentity γ c r B) (hu : Z.Series U)
    {E : Data} (hs : E.step = steps c) (hb : E.constant = B) : SignedProfile E U r := by
  intro s
  filter_upwards [h.explicit hu, hu.odd] with t ht ho hp
  rw [profile,hs,hb,ht hp]
  cases s <;> simp [orient,ho] <;> ring

end PrimeBands
