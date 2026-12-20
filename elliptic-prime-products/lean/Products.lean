module

public import Mean

@[expose] public section
noncomputable section
namespace PrimeBands
open MeasureTheory Real Filter Set

namespace LocalData

theorem factor_pos (E : LocalData) (p : ℕ) : 0 < E.factor p := by
  unfold factor
  split
  next h =>
    have hp : 2 ≤ (p:ℝ) := by exact_mod_cast h.1.two_le
    have hn : (1:ℝ) < √p := by
      rw [← sqrt_one]
      exact sqrt_lt_sqrt (by norm_num) (by linarith)
    apply div_pos _ (by linarith)
    nlinarith [sq_pos_of_pos (sub_pos.mpr hn),sq_sqrt (Nat.cast_nonneg p),
      (le_abs_self _).trans (E.hasse p h.1 h.2)]
  exact one_pos

theorem product_pos (E : LocalData) (x : ℝ) : 0 < E.product x :=
  Finset.prod_pos fun p _ => E.factor_pos p

theorem product_measurable (E : LocalData) : Measurable E.product :=
  (measurable_of_countable (fun n : ℕ => ∏ p ∈ Finset.range (n+1), E.factor p)).comp
    (Monotone.measurable Nat.floor_mono)

theorem ratio_measurable (E : LocalData) (C : ℝ) (r : ℕ) :
    Measurable (ratio E.product C r) := by
  have h := E.product_measurable
  unfold ratio
  fun_prop

theorem ratio_pos (E : LocalData) {C : ℝ} (hc : 0 < C) (r : ℕ) {x : ℝ} (hx : 1 < x) :
    0 < ratio E.product C r x :=
  div_pos (E.product_pos _) (mul_pos hc (pow_pos (log_pos hx) _))

theorem log_factor (E : LocalData) (p : ℕ) (hp : 6 ≤ √p) :
    |log (E.factor p)| ≤ 6 / √p := by
  have hs := sq_sqrt (Nat.cast_nonneg (α := ℝ) p)
  have hp' : 0 < (p:ℝ) := by nlinarith
  have hr : 0 < √p := by linarith
  have hw : |E.factor p - 1| ≤ 3 / √p := by
    unfold factor
    split
    next h =>
      rw [show ((p:ℝ)+1-E.trace p)/p-1 = (1-E.trace p)/p by field_simp; ring,
        abs_div,abs_of_pos hp']
      calc
        _ ≤ (3 * √p) / p := by
          gcongr
          have h' := abs_sub 1 (E.trace p : ℝ)
          rw [abs_one] at h'
          linarith [E.hasse p h.1 h.2]
        _ = _ := by field_simp; nlinarith
    simp; positivity
  have ⟨hl,hu⟩ := abs_le.mp hw
  have hf := E.factor_pos p
  have hh : 3 / √p ≤ 1/2 := by field_simp; linarith
  rw [abs_le']
  rw [show 6 / √p = 2*(3 / √p) by ring]
  have hpos : 0 < 3/√p := by positivity
  constructor
  · linarith [log_le_sub_one_of_pos hf]
  · have h := log_le_sub_one_of_pos (inv_pos.mpr hf)
    rw [log_inv] at h
    refine h.trans ?_
    rw [sub_le_iff_le_add,inv_le_iff_one_le_mul₀ hf]
    nlinarith [show 1/2 ≤ E.factor p by linarith]

private theorem count_short {t y : ℝ} (hy : 2 ≤ y) (ht : t ∈ Ioc y (y + exp (-y/2))) :
    (⌊exp t⌋₊:ℝ) - ⌊exp y⌋₊ ≤ 3*exp (y/2) := by
  have he : exp (-y/2) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have h := abs_exp_sub_one_le (x := t-y) (by rw [abs_of_pos (sub_pos.mpr ht.1)]; linarith [ht.2])
  rw [abs_of_pos (sub_pos.mpr ht.1)] at h
  have hb : exp t - exp y ≤ 2 * exp (y/2) := by
    calc
      _ = exp y * (exp (t-y) - 1) := by rw [mul_sub,← exp_add]; ring_nf
      _ ≤ exp y * (2 * exp (-y/2)) := by
        gcongr
        linarith [ht.2,le_abs_self (exp (t-y)-1)]
      _ = _ := by rw [mul_left_comm,← exp_add]; ring_nf
  linarith [Nat.floor_le (exp_pos t).le,Nat.lt_floor_add_one (exp y),
    one_le_exp_iff.mpr (by linarith : 0 ≤ y/2)]

theorem product_variation (E : LocalData) {y t : ℝ} (hy : 2 ≤ y) (hl : 6 ≤ exp (y/2))
    (ht : t ∈ Ioc y (y + exp (-y/2))) :
    |log (E.product (exp t)) - log (E.product (exp y))| ≤ 18 := by
  have hle := Nat.floor_mono (exp_le_exp.mpr ht.1.le)
  let s := Finset.Ico (⌊exp y⌋₊+1) (⌊exp t⌋₊+1)
  have hc : (s.card:ℝ) ≤ 3*exp (y/2) := by
    unfold s
    rw [Nat.card_Ico,Nat.add_sub_add_right,Nat.cast_sub hle]
    exact count_short hy ht
  have hf (p : ℕ) (h : p ∈ s) : |log (E.factor p)| ≤ 6 / exp (y/2) := by
    have he : exp y < (p:ℝ) := Nat.lt_of_floor_lt (Finset.mem_Ico.mp h).1
    have hg : exp (y/2) ≤ √p := by rw [exp_half]; exact sqrt_le_sqrt he.le
    exact (E.log_factor p (hl.trans hg)).trans (by gcongr)
  unfold product
  rw [log_prod (fun p _ => (E.factor_pos p).ne'),log_prod (fun p _ => (E.factor_pos p).ne'),
    ← Finset.sum_Ico_eq_sub _ (Nat.succ_le_succ hle)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hf).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 6/exp (y/2))).trans
    (le_of_eq (by field_simp; ring))


theorem persistence (E : LocalData) {C : ℝ} (hc : 0 < C) (r : ℕ) :
    ∀ᶠ y : ℝ in atTop, ∀ t ∈ Ioc y (y + exp (-y/2)),
      |scaled E.product C r y| ≤ |scaled E.product C r t| + (18+r)*y := by
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop (2*log 6)] with y hy hl
  intro t ht
  have hy' : 0 < y := by linarith
  have ht' := hy'.trans ht.1
  have h := E.product_variation hy ((log_le_iff_le_exp (by norm_num)).mp (by linarith)) ht
  have hg : |log t - log y| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (log_le_log hy' ht.1.le)),← log_div ht'.ne' hy'.ne']
    refine (log_le_sub_one_of_pos (div_pos ht' hy')).trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ hy']
    linarith [ht.2,exp_le_one_iff.mpr (by linarith : -y/2 ≤ 0)]
  let F := fun v => log (ratio E.product C r (exp v))
  have feq (v : ℝ) (hv : 0 < v) :
      F v = log (E.product (exp v)) - (log C + r * log v) := by
    unfold F ratio
    rw [log_exp,log_div (E.product_pos _).ne' (by positivity),log_mul hc.ne' (by positivity),log_pow]
  have hd : |F t - F y| ≤ 18+r := by
    rw [feq t ht',feq y hy', show ∀ a b c d : ℝ, a-(b+r*c)-(d-(b+r*log y)) =
        (a-d)-r*(c-log y) by intros; ring]
    refine (abs_sub _ _).trans (add_le_add h ?_)
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) hg
  change |y * F y| ≤ |t * F t| + _
  rw [abs_mul,abs_mul,abs_of_pos hy',abs_of_pos ht']
  have hu := (abs_sub_abs_le_abs_sub (F y) (F t)).trans ((abs_sub_comm _ _).le.trans hd)
  nlinarith [mul_le_mul_of_nonneg_right ht.1.le (abs_nonneg (F t))]

/-- Uniform height control, including when the left endpoint is a jump. -/
theorem height (E : LocalData) {B C : ℝ} (hc : 0 < C) (r : ℕ) (hb : 0 ≤ B)
    (hdec : Decay (scaled E.product C r) B) :
    ∀ᶠ y in atTop, rootHeight (scaled E.product C r) y ≤ y/2+(B+1+π*(18+r)) := by
  filter_upwards [eventually_ge_atTop 2,E.persistence hc r] with y hy hp
  exact root_height_bound hdec hb (by positivity) hy hp

end LocalData
end PrimeBands
