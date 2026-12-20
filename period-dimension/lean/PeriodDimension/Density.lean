module

public import PeriodDimension.Jacobi

@[expose] public section
noncomputable section
namespace PeriodDimension
open MeasureTheory Set Real

def rad (t u : ℝ) := (2-u^10)*(1-(1-t)*(1-u^10)^2)

def density (t u : ℝ) := 10*u^4 / √(rad t u)

variable {t u : ℝ}

theorem rad_bounds (ht : t ∈ Ioo (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1) :
    t ≤ rad t u ∧ u^10 ≤ rad t u := by
  have hu0 := hu.1
  have he : u^10 ≤ 1 := pow_le_one₀ hu.1 hu.2
  have hh : (1-u^10)^2 ≤ 1-u^10 := pow_le_of_le_one (sub_nonneg.mpr he)
    (sub_le_self _ (by positivity)) (by decide)
  have hx := mul_le_of_le_one_left (sq_nonneg (1-u^10))
    (sub_le_self (1:ℝ) ht.1.le)
  have hy := mul_le_of_le_one_right (sub_nonneg.mpr ht.2.le)
    (hh.trans (sub_le_self _ (by positivity)))
  have h : t ≤ 1-(1-t)*(1-u^10)^2 := by linarith
  have hb : 1-(1-t)*(1-u^10)^2 ≤ rad t u :=
    le_mul_of_one_le_left (ht.1.le.trans h) (by linarith)
  exact ⟨h.trans hb,le_trans (by linarith) hb⟩

theorem density_bound (ht : t ∈ Ioo (0:ℝ) 1) (hu : u ∈ Icc (0:ℝ) 1) :
    t * (density t u)^10 ≤ 10^10 := by
  obtain ⟨h1,h2⟩ := rad_bounds ht hu
  have hr := ht.1.trans_le h1
  have hh := mul_le_mul h1 (pow_le_pow_left₀ (by positivity) h2 4) (by positivity) hr.le
  have he : (√(rad t u))^10 = rad t u ^5 := by
    rw [show 10 = 2*5 from rfl,pow_mul,Real.sq_sqrt hr.le]
  rw [density,div_pow,he,← mul_div_assoc,div_le_iff₀ (by positivity)]
  convert mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ 10^10) using 1 <;> ring

theorem elliptic_substitution (ht : t ∈ Ioo (0:ℝ) 1) :
    elliptic (1-t) = ∫ u in Icc (0:ℝ) 1, density t u := by
  let g : ℝ → ℝ := fun x => 1 / √((1-x^2)*(1-(1-t)*x^2))
  have he := integral_Icc_deriv_smul_of_deriv_nonpos
    (f:=fun u : ℝ => 1-u^10) (f':=fun u => -(10*u^9)) (g:=g) (by fun_prop)
    (fun x _ => by convert (hasDerivAt_id' x |>.pow 10).const_sub 1 using 1; norm_num)
    (fun x hx => by have := hx.1; exact neg_nonpos.mpr (by positivity))
    (zero_le_one (α:=ℝ))
  simp only [one_pow,sub_self,zero_pow (by decide : 10 ≠ 0),sub_zero,smul_eq_mul,
    neg_mul,integral_neg,neg_inj] at he
  unfold elliptic
  rw [← he,
    integral_Icc_eq_integral_Ioo,integral_Icc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  dsimp only [g,density]
  have hx0 := hx.1
  have hrad := ht.1.trans_le (rad_bounds ht (Ioo_subset_Icc_self hx)).1
  have eq : (1-(1-x^10)^2)*(1-(1-t)*(1-x^10)^2) = (x^5)^2 * rad t x := by
    unfold rad
    ring
  rw [eq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]
  field_simp

end PeriodDimension
