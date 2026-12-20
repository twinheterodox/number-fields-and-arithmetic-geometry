module

public import PeriodDimension.Density
public import PeriodDimension.Integrals

@[expose] public section
noncomputable section
namespace PeriodDimension
open MeasureTheory Set Real

abbrev Base := Fin 10 → ℝ
def top11 (t : ℝ) (u : Base) := constant11 * t * (1-t) * ∏ i, density t (u i)
def numerator (t : ℝ) (u : Base) := constant11 * t * (1-t) * ∏ i, (10*(u i)^4)
def denominator (t : ℝ) (u : Base) := ∏ i, rad t (u i)
def cap : ℝ := constant11 * 10^10

theorem constant_pos : 0 < constant11 := by unfold constant11; positivity

variable {t : ℝ} {u : Base}

theorem top_nn (ht : t ∈ Ioo (0:ℝ) 1) (v : Base) : 0 ≤ top11 t v := by
  have h0 := ht.1
  have h1 := sub_pos.mpr ht.2
  have hc := constant_pos
  unfold top11
  exact mul_nonneg (by positivity) (Finset.prod_nonneg (fun _ _ => by unfold density; positivity))

theorem bounded_top (ht : t ∈ Ioo (0:ℝ) 1) (hu : u ∈ cube 10) : top11 t u ≤ cap := by
  have h0 := ht.1
  have h1 := sub_pos.mpr ht.2
  have hc := constant_pos
  have pd : 0 ≤ ∏ i, density t (u i) :=
    Finset.prod_nonneg (fun _ _ => by unfold density; positivity)
  have bound : t * ∏ i, density t (u i) ≤ 10^10 := by
    apply le_of_pow_le_pow_left₀ (n:=10) (by positivity) (by positivity)
    have hh := Finset.prod_le_prod₀ (s:=Finset.univ)
      (f:=fun i => t * (density t (u i))^10) (g:=fun _ => (10:ℝ)^10)
      (fun _ _ => by positivity) (fun i _ => density_bound ht (hu i (mem_univ i)))
    simpa only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
      Finset.prod_pow,mul_pow] using hh
  rw [top11,cap, mul_right_comm, mul_assoc constant11 t]
  exact (mul_le_of_le_one_right (by positivity) (sub_le_self _ h0.le)).trans
    (mul_le_mul_of_nonneg_left bound hc.le)

theorem top_cont (ht : t ∈ Ioo (0:ℝ) 1) : ContinuousOn (top11 t) (cube 10) := by
  refine continuousOn_const.mul (continuousOn_finsetProd _ fun i _ => ?_)
  unfold density
  refine ContinuousOn.div (by fun_prop) (by unfold rad; fun_prop) ?_
  exact fun v hv => (Real.sqrt_pos.mpr
    (ht.1.trans_le (rad_bounds ht (hv i (mem_univ i))).1)).ne'

theorem top_eq (ht : t ∈ Ioo (0:ℝ) 1) (hu : u ∈ cube 10) {z : ℝ} (hz : 0 ≤ z) :
    z^2 * denominator t u ≤ numerator t u ^ 2 ↔ z ≤ top11 t u := by
  have hp (i : Fin 10) := ht.1.trans_le (rad_bounds ht (hu i (mem_univ i))).1
  have he : denominator t u = (∏ i, √(rad t (u i))) ^ 2 := by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ => (Real.sq_sqrt (hp i).le).symm
  have hd : 0 < ∏ i, √(rad t (u i)) :=
    Finset.prod_pos fun i _ => Real.sqrt_pos.mpr (hp i)
  have hn : 0 ≤ numerator t u := by
    have ht0 := ht.1
    have h1 := sub_pos.mpr ht.2
    have hc := constant_pos
    exact mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => by positivity)
  simp only [top11,density,Finset.prod_div_distrib,← mul_div_assoc]
  rw [he,← mul_pow,sq_le_sq₀ (mul_nonneg hz hd.le) hn,← le_div_iff₀ hd]
  rfl

theorem top_integral (ht : t ∈ Ioo (0:ℝ) 1) :
    (∫ u in cube 10, top11 t u) = amount t := by
  unfold top11 cube amount
  rw [integral_const_mul,volume_pi, Measure.restrict_pi_pi,integral_fintype_prod_eq_pow,
    Fintype.card_fin, elliptic_substitution ht]

end PeriodDimension
