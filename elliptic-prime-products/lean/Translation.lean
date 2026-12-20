module

public import PrimeBands
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section

namespace PrimeBands
open Real Set MeasureTheory Filter

def scaled (P : ℝ → ℝ) (C : ℝ) (r : ℕ) (y : ℝ) : ℝ :=
  y * log (ratio P C r (exp y))

theorem translate_eq {P : ℝ → ℝ} {C q t : ℝ} {r : ℕ}
    (hp : 0 < P (exp (q+t))) (hc : 0 < C) (hq : 0 < q) (ht : 0 < q+t) :
    translated P C r q t = q / (q+t) * scaled P C r (q+t) +
      r * (q * log ((q+t)/q)) := by
  unfold translated scaled ratio
  rw [log_exp, log_div hp.ne' (by positivity), log_div hp.ne' (by positivity),
    log_div ht.ne' hq.ne', log_mul hc.ne' (by positivity),
    log_mul hc.ne' (by positivity), log_pow, log_pow]
  field_simp
  ring

/-- A one-sided tangent estimate for log applied at both endpoints. -/
theorem log_center_bias {q t : ℝ} (hq : 0 < q) (ht : 0 < q+t) :
    |q * log ((q+t)/q) - t| ≤ t^2 / (q+t) := by
  have hu := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos ht hq)) hq.le
  have hl := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (inv_pos.mpr (div_pos ht hq))) hq.le
  rw [log_inv, inv_div] at hl
  rw [abs_le']
  constructor
  · refine le_trans (b := 0) ?_ (by positivity)
    rw [sub_nonpos]
    convert hu using 1
    field_simp
    ring
  · rw [neg_sub]
    calc
      _ = t + q * -log ((q+t)/q) := by ring
      _ ≤ t + q * (q / (q+t) - 1) := by gcongr
      _ = _ := by field_simp; ring

private theorem center_bounds {q t L ε : ℝ} (hL : 1 ≤ L) (ht : |t| ≤ L)
    (he : 0 < ε) (he' : ε ≤ 1) (hsize : 2*L^2 ≤ q*ε) :
    0 < q ∧ 0 < q+t ∧ q/(q+t) ≤ 2 ∧ |q/(q+t)-1| ≤ ε ∧
    |q * log ((q+t)/q) - t| ≤ ε ∧ 1 ≤ (q+t)*ε := by
  have hL2 : L ≤ L^2 := by nlinarith
  have hq : 0 < q := pos_of_mul_pos_left (by linarith : 0 < q*ε) he.le
  have hhalf : 2*L ≤ q := by nlinarith
  have ht' := abs_le.mp ht
  have hqt : 0 < q+t := by linarith
  have hz : L^2 ≤ (q+t)*ε := by nlinarith [mul_le_mul_of_nonneg_right ht'.1 he.le]
  refine ⟨hq,hqt,(div_le_iff₀ hqt).mpr (by linarith),?_,?_,by linarith⟩
  · rw [show q/(q+t)-1 = -t/(q+t) by field_simp; ring, abs_div, abs_neg,
      abs_of_pos hqt, div_le_iff₀ hqt]
    linarith
  · refine (log_center_bias hq hqt).trans ((div_le_iff₀ hqt).mpr ?_)
    nlinarith [sq_abs t, sq_le_sq₀ (abs_nonneg t) (by linarith : 0 ≤ L) |>.mpr ht]

private theorem pointwise_translation {P U : ℝ → ℝ} {C q t K L ε : ℝ} {r : ℕ}
    (hp : 0 < P (exp (q+t))) (hc : 0 < C) (hk : 0 ≤ K)
    (hL : 1 ≤ L) (ht : |t| ≤ L) (he : 0 < ε) (he' : ε ≤ 1)
    (hsize : 2*L^2 ≤ q*ε)
    (hz : |scaled P C r (q+t) - U (q+t)| ≤ K/(q+t)) :
    (translated P C r q t - (U t + r*t))^2 ≤
      12 * (U (q+t) - U t)^2 + (3 * ε^2) * (U t)^2 +
      3 * (2*K+r)^2 * ε^2 := by
  obtain ⟨hq,hqt,hdiv,herr,hlog,hl⟩ := center_bounds hL ht he he' hsize
  have hz' : |scaled P C r (q+t) - U (q+t)| ≤ K*ε := by
    apply hz.trans
    rw [div_le_iff₀ hqt]
    nlinarith [mul_le_mul_of_nonneg_left hl hk]
  have hb : |translated P C r q t - (U t + r*t)| ≤
      2 * |U (q+t)-U t| + ε * |U t| + (2*K+r)*ε := by
    rw [translate_eq hp hc hq hqt]
    let u := q/(q+t)
    have hu : 0 < u := div_pos hq hqt
    rw [show q / (q+t) * scaled P C r (q+t) + r * (q * log ((q+t)/q)) - (U t + r*t) =
        u * (scaled P C r (q+t)-U (q+t)) + u * (U (q+t)-U t) + (u-1)*U t +
          r * (q * log ((q+t)/q)-t) by unfold u; ring]
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add_left (abs_add_le _ _) _).trans ?_
    refine (add_le_add_left (add_le_add_left (abs_add_le _ _) _) _).trans ?_
    simp only [abs_mul, abs_of_pos hu, Nat.abs_cast]
    calc
      _ ≤ 2 * (K*ε) + 2 * |U (q+t)-U t| + ε * |U t| + r * ε := by
        change u ≤ 2 at hdiv
        change |u-1| ≤ ε at herr
        gcongr
      _ = _ := by ring
  have h1 := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs] at h1
  refine h1.trans ?_
  have three (a b c : ℝ) : (a+b+c)^2 ≤ 3*a^2+3*b^2+3*c^2 := by
    nlinarith [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (b-c)]
  refine (three _ _ _).trans ?_
  simp only [mul_pow, sq_abs]
  exact le_of_eq (by ring)

/-- The sharp comparison used as the input from Section 2, in the
almost-everywhere form needed for translation. -/
def Sharp (P U : ℝ → ℝ) (C : ℝ) (r : ℕ) (K : ℝ) : Prop :=
  ∀ᵐ y : ℝ, 2 ≤ y → |scaled P C r y - U y| ≤ K/y

/-- Quantitative local transfer for Proposition 7. All constants are independent
of the center and the location of the interval in the window. -/
theorem translated_estimate {P U : ℝ → ℝ} {C q K A D L ε a b : ℝ} {r : ℕ}
    (hP : Measurable P) (hU : Measurable U)
    (hp : ∀ x > 0, 0 < P x) (hc : 0 < C) (hk : 0 ≤ K)
    (hsharp : Sharp P U C r K) (hu : UnitBound U A)
    (hrec : UnitBound (fun t => U (q+t) - U t) (D*ε^2))
    (hL : 1 ≤ L) (he : 0 < ε) (he' : ε ≤ 1)
    (hstart : 2 ≤ q-L) (hsize : 2*L^2 ≤ q*ε)
    (ha : -L ≤ a) (hb : b ≤ L) (hab : b-a ≤ 1) :
    SqBound (fun t => translated P C r q t - (U t + r*t)) a b
      ((12*D + 3*A + 3*(2*K+r)^2)*ε^2) := by
  obtain ⟨hu',hA⟩ := hu a b hab
  obtain ⟨hv,hD⟩ := hrec a b hab
  let B := 3*(2*K+r)^2*ε^2
  let f := fun t => translated P C r q t - (U t + r*t)
  let g := fun t => 12 * (U (q+t) - U t)^2 + (3*ε^2)*(U t)^2 + B
  have hi : IntegrableOn (fun _ : ℝ => B) (Ioc a b) :=
    integrableOn_const measure_Ioc_lt_top.ne
  have hg : IntegrableOn g (Ioc a b) :=
    ((hv.const_mul 12).add (hu'.const_mul (3*ε^2))).add hi
  have hmeas : Measurable f := by
    unfold f translated
    fun_prop
  have hpt : ∀ᵐ t ∂volume.restrict (Ioc a b), f t ^ 2 ≤ g t := by
    have hz := (quasiMeasurePreserving_add_left volume q).ae hsharp
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hz] with t ht hzt
    have ht' : |t| ≤ L := abs_le.mpr ⟨ha.trans ht.1.le,ht.2.trans hb⟩
    exact pointwise_translation (hp _ (exp_pos _)) hc hk hL ht' he he' hsize
      (hzt (by linarith [ht.1]))
  have hf : IntegrableOn (fun t => f t ^ 2) (Ioc a b) :=
    hg.mono_nonneg (hmeas.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun _ => sq_nonneg _) hpt
  refine ⟨hf, (integral_mono_ae hf hg hpt).trans ?_⟩
  have hlen : volume.real (Ioc a b) ≤ 1 := by
    rw [volume_real_Ioc]
    exact max_le hab zero_le_one
  have hB : 0 ≤ B := by unfold B; positivity
  dsimp only [g]
  have hj : IntegrableOn (fun t => 12 * (U (q+t)-U t)^2 + (3*ε^2)*(U t)^2) (Ioc a b) :=
    (hv.const_mul 12).add (hu'.const_mul (3*ε^2))
  rw [integral_add hj hi,
    integral_add (hv.const_mul 12) (hu'.const_mul (3*ε^2)),
    integral_const_mul, integral_const_mul, setIntegral_const, smul_eq_mul]
  calc
    _ ≤ 12 * (D*ε^2) + 3*ε^2*A + 1 * B := by gcongr
    _ = _ := by unfold B; ring

theorem eps_le {T : ℝ} (h : 0 < T) : eps T ≤ 1 := by
  have hz := log_le_sub_one_of_pos (show 0 < √T/2 by positivity)
  rw [log_div (by positivity) (by norm_num), log_sqrt h.le] at hz
  rw [eps, div_le_iff₀ (by positivity : 0 < √T)]
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

def transferConstant (A D K : ℝ) (r : ℕ) := 12*D + 3*A + 3*(2*K+r)^2

/-- Proposition 7 with an explicit constant. The hypotheses are the sharp
comparison of Proposition 5, the unit bound of Lemma 3, and the recurrence
of Lemma 6 at this center. It suffices that q ≥ 2T. -/
theorem proposition_seven {P U : ℝ → ℝ} {C q K A D T : ℝ} {r : ℕ}
    (hP : Measurable P) (hU : Measurable U)
    (hp : ∀ x > 0, 0 < P x) (hc : 0 < C) (hk : 0 ≤ K)
    (hsharp : Sharp P U C r K) (hu : UnitBound U A)
    (hrec : UnitBound (fun t => U (q+t) - U t) (D * eps T ^ 2))
    (ht : 0 < T) (hL : 1 ≤ log T) (hq : 2*T ≤ q) :
    ∀ a b : ℝ, -log T ≤ a → b ≤ log T → b-a ≤ 1 →
      SqBound (fun t => translated P C r q t - (U t + r*t)) a b
        (transferConstant A D K r * eps T ^ 2) := by
  have he : 0 < eps T := div_pos (by linarith) (sqrt_pos_of_pos ht)
  have hz := eps_le ht
  have hlu : log T ≤ √T := by
    simpa using (div_le_iff₀ (sqrt_pos_of_pos ht)).mp hz
  have hsize : 2*(log T)^2 ≤ q*eps T := by
    calc
      _ ≤ 2*√T * log T := by nlinarith
      _ = 2*T * eps T := by
        unfold eps
        field_simp
        rw [sq_sqrt ht.le]
      _ ≤ q * eps T := by gcongr
  exact fun _ _ ha hb hab => translated_estimate hP hU hp hc hk hsharp hu hrec
    hL he hz (by linarith [log_le_sub_one_of_pos ht]) hsize ha hb hab

/-- The arithmetic profile of Lemma 4, allowing a null set separately
on either side of the origin. -/
def SignedProfile (E : Data) (U : ℝ → ℝ) (r : ℕ) : Prop :=
  ∀ s, ∀ᵐ t : ℝ, 0 < t →
    profile E t = orient s (U (orient s t) + r * orient s t)

theorem SqBound.reflect {f : ℝ → ℝ} {a b B : ℝ} (hle : a ≤ b)
    (h : SqBound f (-b) (-a) B) : SqBound (fun t => -f (-t)) a b B := by
  have hle' := neg_le_neg hle
  have i := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle').mpr h.1).comp_sub_left 0
  simp only [zero_sub, neg_neg] at i
  simp only [SqBound, neg_sq]
  refine ⟨i.2, ?_⟩
  have eq := intervalIntegral.integral_comp_sub_left (a := a) (b := b) (fun t => f t ^ 2) 0
  simp only [zero_sub, intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle'] at eq
  exact eq.le.trans h.2

theorem SqBound.changeAE {f g : ℝ → ℝ} {a b B : ℝ} (h : SqBound f a b B)
    (he : ∀ᵐ t ∂volume.restrict (Ioc a b), f t = g t) : SqBound g a b B := by
  have hsq : (fun t => f t ^ 2) =ᵐ[volume.restrict (Ioc a b)] fun t => g t ^ 2 :=
    he.mono fun t e => congrArg (· ^ 2) e
  exact ⟨h.1.congr hsq, (integral_congr_ae hsq).symm.le.trans h.2⟩

theorem signed_residual_bound {E : Data} {U : ℝ → ℝ} {q r : ℕ} {C L B : ℝ}
    (hn : E.normal q = C * (q:ℝ)^r) (hprof : SignedProfile E U r)
    (htr : ∀ a b : ℝ, -L ≤ a → b ≤ L → b-a ≤ 1 →
      SqBound (fun t => translated E.product C r q t - (U t + r*t)) a b B)
    (s : Bool) {a b : ℝ} (ha : 0 ≤ a) (hle : a ≤ b) (hb : b ≤ L) (hab : b-a ≤ 1) :
    SqBound (residual E q s) a b B := by
  cases s
  · refine ((htr (-b) (-a) (by linarith) (by linarith) (by linarith)).reflect hle).changeAE ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae (hprof false)]
      with t ht hp
    rw [residual, hp (ha.trans_lt ht.1), observed, hn]
    simp only [orient,translated,Bool.false_eq_true, ↓reduceIte]
    ring
  · refine (htr a b (by linarith) hb hab).changeAE ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae (hprof true)]
      with t ht hp
    rw [residual, hp (ha.trans_lt ht.1), observed, hn]
    rfl

end PrimeBands
