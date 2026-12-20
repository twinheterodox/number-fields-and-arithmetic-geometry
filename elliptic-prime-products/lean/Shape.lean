module
public import Normalize
@[expose] public section
noncomputable section
namespace PrimeBands
open Real MeasureTheory Filter Set

theorem arch_bound {t : ℝ} (ht : 0 < t) : |log (1-exp (-t))| ≤ 1/t := by
  have hp : 0 < 1-exp (-t) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  have hh := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at hh
  rw [abs_of_nonpos (log_nonpos hp.le (sub_le_self _ (exp_pos _).le))]
  refine hh.trans ?_
  have he : 0 < exp t := exp_pos _
  have he' : 0 < exp t - 1 := sub_pos.mpr (one_lt_exp_iff.mpr ht)
  rw [exp_neg,show (1-(exp t)⁻¹)⁻¹-1 = 1/(exp t - 1) by
    rw [← div_self he.ne', ← one_div (exp t), ← sub_div, inv_div]; field_simp; ring]
  exact one_div_le_one_div_of_le ht (by linarith [add_one_le_exp t])

theorem sharp_from_variation {γ c : ℕ → ℝ} {Z : Counts γ} (E : LocalData) {C B K : ℝ}
    {r : ℕ} {U : ℝ → ℝ} (hc : 0 < C) (hu : Z.Series U)
    (hint : IntegratedIdentity γ c r B)
    (hs : OffExceptional (ratio E.product C r))
    (hk : 0 ≤ K) (hV : Variation (fun y => logSum E.coeff y - logSum c y) K) :
    ∃ H : ℝ, 0 ≤ H ∧ Sharp E.product U C r H := by
  let w := fun t => logSum E.coeff t - logSum c t + B + log (1-exp (-t))
  have hw : Variation w (K+2) := by
    intro a b ha hab
    have hap : 0 < a := by linarith
    have h₁ := arch_bound hap
    have h₂ := (arch_bound (hap.trans_le hab)).trans (one_div_le_one_div_of_le hap hab)
    have h₃ := hV a b ha hab
    dsimp only at h₃
    unfold w
    rw [add_div,abs_le]
    constructor <;> linarith [abs_le.mp h₁,abs_le.mp h₂,abs_le.mp h₃,
      show 2/a = 1/a + 1/a by ring]
  let D := ∑' i, 4*(1/(γ i)^2)
  have hd : 0 ≤ D := tsum_nonneg fun i => by positivity
  have hp (a b) : |∫ t in a..b, U t| ≤ 2*D := by
    rw [hu.integral]
    exact (abs_sub _ _).trans ((add_le_add (Z.bounded_primitive b)
      (Z.bounded_primitive a)).trans (two_mul D).ge)
  have he : ∀ᵐ t : ℝ, 2 ≤ t → logSum E.coeff t = r*t + w t + U t := by
    filter_upwards [hint.explicit hu] with t ht ht'
    unfold w logSum
    rw [ht (by linarith)]
    ring
  obtain ⟨A,ha,hU⟩ := hu.unit
  refine ⟨2*(K+2)+3*(2*D),by positivity,?_⟩
  filter_upwards [weighted_change E hc r (by positivity : 0 ≤ K+2) (by positivity : 0 ≤ 2*D)
    hw hu.locally hp he] with a h ha'
  have h' := identify hs ha hU a (remainder E C r U a) (h ha')
  have hap : 0 < a := by linarith
  unfold scaled
  rw [show a * log (ratio E.product C r (exp a)) - U a = a * remainder E C r U a by
    unfold remainder; field_simp,abs_mul,abs_of_pos hap]
  refine (mul_le_mul_of_nonneg_left h' hap.le).trans (le_of_eq ?_)
  field_simp

end PrimeBands
