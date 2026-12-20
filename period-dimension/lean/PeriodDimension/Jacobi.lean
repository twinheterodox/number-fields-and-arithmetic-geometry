module

public import PeriodDimension.Brown

@[expose] public section
noncomputable section
namespace PeriodDimension
open MeasureTheory Set Real

def constant11 : ℝ := 8192 / (10:ℕ).factorial

def amount (t : ℝ) : ℝ := constant11 * t * (1-t) * elliptic (1-t)^10

/-- The factor 256 comes from taking the eighth power of the eta identity. -/
theorem discriminant {t a b c η : ℝ} (hδ : delta (axis t) = η^24)
    (hη : 2*η^3 = a*b*c) (ha : a^4 = t*b^4) (hc : c^4 = (1-t)*b^4)
    (hb : b^2 = 2 * elliptic t / π) :
    delta (axis t) = t^2 * (1-t)^2 / 256 * (2 * elliptic t / π)^12 := by
  calc
    _ = (2*η^3)^8/256 := by rw [hδ]; ring
    _ = (a^4)^2 * b^8 * (c^4)^2/256 := by rw [hη]; ring
    _ = _ := by rw [ha,hc,← hb]; ring

theorem jacobi.normalization (hj : jacobi) :
    critical 10 = ((∫ t in Ioo (0:ℝ) 1, amount t) : ℝ) := by
  obtain ⟨hb,he⟩ := hj
  have eq : completed 10 = (4 / π^11) *
      ∫ t in Ioo (0:ℝ) 1, t * (1-t) * elliptic (1-t)^10 := by
    change (∫ y in Ioi (0:ℝ), delta y * y^10) = _
    rw [← hb.image_eq,integral_image_eq_integral_abs_deriv_smul
      measurableSet_Ioo (fun t ht => (he t ht).2.1.hasDerivWithinAt) hb.injOn,
      ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    obtain ⟨hk,_,a,b,c,η,hδ,hη,ha,hc,hb'⟩ := he t ht
    have hd := discriminant hδ hη ha hc hb'
    have ht' := ht.1
    have ht'' := sub_pos.mpr ht.2
    have neg : slope t < 0 :=
      div_neg_of_neg_of_pos (neg_neg_of_pos pi_pos) (by positivity)
    dsimp only
    rw [smul_eq_mul,abs_of_neg neg,hd]
    unfold axis slope
    field_simp
    ring
  have int : (∫ t in Ioo (0:ℝ) 1, amount t) = constant11 *
      ∫ t in Ioo (0:ℝ) 1, t * (1-t) * elliptic (1-t)^10 := by
    simp only [amount,mul_assoc,integral_const_mul]
  rw [critical,eq,int]
  norm_num [constant11,Nat.factorial]
  have hn : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  field_simp
  ring

end PeriodDimension
