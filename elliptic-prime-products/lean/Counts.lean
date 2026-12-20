module

public import Returns

@[expose] public section
noncomputable section
namespace PrimeBands
open Real MeasureTheory Set Filter
open scoped Topology

/-- Upper half of the zero count with its leading constant, and the
Poisson kernel bound at an ordinate. The variable x is log height. -/
structure Counts (γ : ℕ → ℝ) where
  pos : ∀ i, 0 < γ i
  J : ℝ → Finset ℕ
  mem : ∀ i x, i ∈ J x ↔ γ i ≤ exp x
  B : ℝ
  W : ℝ
  bpos : 0 ≤ B
  wpos : 0 ≤ W
  count : ∀ x ≥ 0, ((J x).card:ℝ) ≤ (x/π + B)*exp x
  localCount : ∀ i (s : Finset ℕ), ∑ j ∈ s, weight (γ i-γ j) ≤ W * max 1 (log (γ i))

namespace Counts

variable {γ : ℕ → ℝ} (Z : Counts γ)

theorem mem_log (i x) : i ∈ Z.J x ↔ log (γ i) ≤ x :=
  (Z.mem i x).trans (log_le_iff_le_exp (Z.pos i)).symm

theorem mono : Monotone Z.J := by
  intro x y hxy i hi
  exact (Z.mem_log i y).mpr (((Z.mem_log i x).mp hi).trans hxy)

theorem cofinal : Tendsto Z.J atTop atTop := by
  apply tendsto_atTop.2
  intro s
  induction s using Finset.induction_on with
  | empty => exact Eventually.of_forall (fun _ => Finset.empty_subset _)
  | @insert a s _ ih =>
    filter_upwards [eventually_ge_atTop (log (γ a)), ih] with x hx h
    exact Finset.insert_subset ((Z.mem_log a x).mpr hx) h

def L := 1/π + Z.B

theorem Lpos : 0 < Z.L := add_pos_of_pos_of_nonneg (by positivity) Z.bpos

theorem coarse {x : ℝ} (hx : 1 ≤ x) : ((Z.J x).card:ℝ) ≤ Z.L*exp x*x := by
  refine (Z.count x (by linarith)).trans ?_
  rw [mul_right_comm Z.L]
  refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
  unfold L
  simp only [div_eq_mul_inv]; nlinarith [Z.bpos]

theorem rows {x : ℝ} (hx : 1 ≤ x) (i) (hi : i ∈ Z.J x) :
    ∑ j ∈ Z.J x, weight (γ i-γ j) ≤ Z.W*x :=
  (Z.localCount i _).trans (mul_le_mul_of_nonneg_left
    (max_le hx ((Z.mem_log i x).mp hi)) Z.wpos)

theorem count_weighted (s : Finset ℕ) (f : ℝ → ℝ) (x : ℝ) (hx : 0 ≤ x) (hf : 0 ≤ f x) :
    (∑ i ∈ s, (Ioi (log (γ i))).indicator f x) ≤ (x/π + Z.B)*exp x*f x := by
  have h : s.filter (fun i => log (γ i) < x) ⊆ Z.J x := by
    intro i hi
    exact (Z.mem_log i x).mpr (Finset.mem_filter.mp hi).2.le
  simp only [Set.indicator, mem_Ioi,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr (Finset.card_le_card h)).trans (Z.count x hx)) hf

private theorem decay_integral (R : ℝ) :
    IntegrableOn (fun x => x^2 * exp (-x)) (Ioi R) ∧
    (∫ x in Ioi R, x^2 * exp (-x)) = (R^2+2*R+2)*exp (-R) := by
  let F := fun x : ℝ => -((x^2+2*x+2)*exp (-x))
  have hd (x : ℝ) (_ : x ∈ Ici R) : HasDerivAt F (x^2 * exp (-x)) x := by
    have h := hasDerivAt_id' x
    unfold F
    convert ((((h.pow 2).add (h.const_mul 2)).add_const 2).mul h.neg.exp).neg using 1
    simp only [Pi.neg_apply,Pi.pow_apply,Pi.add_apply]
    ring
  have ht : Tendsto F atTop (𝓝 0) := by
    have t := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).add
      ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul 2)).add
        ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).const_mul 2)
    simpa only [F,add_mul,mul_assoc,pow_one,pow_zero,one_mul,mul_zero,add_zero,neg_zero] using t.neg
  have hi := integrableOn_Ioi_deriv_of_nonneg' hd (fun _ _ => by positivity) ht
  exact ⟨hi,by rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hi ht,zero_sub]; simp [F]⟩

/-- Uniform control of the weighted square sum for *any* finite subset of
the omitted ordinates. -/
theorem tail_sum {R : ℝ} (hr : 1 ≤ R) (s : Finset ℕ)
    (h : ∀ i ∈ s, R < log (γ i)) :
    (∑ i ∈ s, (1 / (γ i)^2) * log (γ i)) ≤ 10*Z.L*R^2/exp R := by
  let f := fun i => (Ioi (log (γ i))).indicator (fun x => (2*log (γ i)) * exp (-2*x))
  have hi (i) (_ : i ∈ s) : IntegrableOn (f i) (Ioi R) :=
    (IntegrableOn.indicator ((integrableOn_exp_mul_Ioi (by norm_num : (-2:ℝ)<0) R).const_mul
      (2*log (γ i))) measurableSet_Ioi)
  have eq (i) (hi' : i ∈ s) :
      1/(γ i)^2 * log (γ i) = ∫ x in Ioi R, f i x := by
    unfold f
    rw [setIntegral_indicator measurableSet_Ioi,inter_eq_self_of_subset_right
      (Ioi_subset_Ioi (h i hi').le),integral_const_mul,integral_exp_mul_Ioi (by norm_num),
      show -2*log (γ i) = -(log (γ i)+log (γ i)) by ring,exp_neg,exp_add,exp_log (Z.pos i)]
    ring
  have hg : IntegrableOn (fun x => 2*Z.L*(x^2*exp (-x))) (Ioi R) :=
    (decay_integral R).1.const_mul _
  rw [Finset.sum_congr rfl eq,← integral_finsetSum s hi]
  refine (setIntegral_mono_on (integrable_finsetSum s hi) hg measurableSet_Ioi ?_).trans ?_
  · intro x hx
    have hx' : 1 ≤ x := hr.trans (mem_Ioi.mp hx).le
    have hx0 : 0 ≤ x := by linarith
    let g := fun u => (2*u) * exp (-2*u)
    have hf (i) (_ : i ∈ s) : f i x ≤ (Ioi (log (γ i))).indicator g x := by
      unfold f g
      by_cases hm : log (γ i) < x
      · rw [indicator_of_mem hm,indicator_of_mem hm]
        gcongr
      · rw [indicator_of_notMem hm,indicator_of_notMem hm]
    refine (Finset.sum_le_sum hf).trans ((Z.count_weighted s g x hx0 (by unfold g; positivity)).trans ?_)
    have hb : x/π+Z.B ≤ Z.L*x := by unfold L; simp only [div_eq_mul_inv]; nlinarith [Z.bpos]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (exp_pos x).le)
      (by unfold g; positivity : 0 ≤ g x)).trans ?_
    unfold g
    rw [show exp (-x) = exp x * exp (-2*x) by rw [← exp_add]; ring_nf]
    exact le_of_eq (by ring)
  · rw [integral_const_mul,(decay_integral R).2,exp_neg,div_eq_mul_inv]
    have hl := Z.Lpos
    have hR : R^2+2*R+2 ≤ 5*R^2 := by nlinarith
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hR (by positivity : 0 ≤ (exp R)⁻¹))
      (by positivity : 0 ≤ 2*Z.L)).trans (le_of_eq (by ring))

include Z in
theorem square_summable : Summable fun i => 1 / (γ i)^2 := by
  apply summable_of_sum_le (c := 10*Z.L*1^2/exp 1 + ∑ i ∈ Z.J 1, 1/(γ i)^2)
    (fun i => by change 0 ≤ 1/(γ i)^2; positivity)
  intro s
  have hn (i) (hi : i ∈ s \ Z.J 1) : 1 < log (γ i) :=
    lt_of_not_ge fun hh => (Finset.mem_sdiff.mp hi).2 ((Z.mem_log i 1).mpr hh)
  have eq : s \ (s ∩ Z.J 1) = s \ Z.J 1 := Finset.sdiff_inter_self_left _ _
  rw [← Finset.sum_sdiff (show s ∩ Z.J 1 ⊆ s from Finset.inter_subset_left),eq]
  refine add_le_add (le_trans (Finset.sum_le_sum fun i hi =>
    le_mul_of_one_le_right (by positivity : 0 ≤ 1/(γ i)^2) (hn i hi).le)
      (Z.tail_sum le_rfl _ hn)) ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ => by positivity

def tailConstant := exp 1 * 80 * Z.W * Z.L

theorem tailConstant_nonneg : 0 ≤ Z.tailConstant := by
  have := Z.wpos
  have := Z.Lpos
  unfold tailConstant
  positivity

theorem finite_tail {R : ℝ} (hr : 1 ≤ R) (s : Finset ℕ)
    (h : ∀ i ∈ s, R < log (γ i)) :
    UnitBound (truncation γ s) (Z.tailConstant*R^2/exp R) := by
  let c : ℕ → ℂ := fun i => ↑(2 / γ i)
  have he : truncation γ s = fun x => (packet γ c s x).im := by
    ext x
    rw [packet,truncation,Complex.im_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [c,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
      phase, Complex.exp_ofReal_mul_I_im,wave]
    ring
  rw [he]
  apply (packet_bound γ c s).mono
  have hb (i) (hi : i ∈ s) : ‖c i‖^2 * (∑ j ∈ s, weight (γ i-γ j)) ≤
      4*Z.W * (1/(γ i)^2 * log (γ i)) := by
    have hZ := Z.localCount i s
    rw [max_eq_right (hr.trans (h i hi).le)] at hZ
    refine (mul_le_mul_of_nonneg_left hZ (sq_nonneg ‖c i‖)).trans ?_
    unfold c
    rw [Complex.norm_real,norm_eq_abs,sq_abs,div_pow]
    exact le_of_eq (by ring)
  have h1 := Finset.sum_le_sum hb
  rw [← Finset.mul_sum] at h1
  have h2 := h1.trans (mul_le_mul_of_nonneg_left (Z.tail_sum hr s h)
    (mul_nonneg (by norm_num) Z.wpos))
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ) ≤ 2))
    (exp_pos _).le).trans (le_of_eq (by unfold tailConstant; ring))

theorem difference {R T : ℝ} (hr : 1 ≤ R) (h : R ≤ T) :
    UnitBound (fun y => truncation γ (Z.J T) y - truncation γ (Z.J R) y)
      (Z.tailConstant*R^2/exp R) := by
  have he : (fun y => truncation γ (Z.J T) y - truncation γ (Z.J R) y) =
      truncation γ (Z.J T \ Z.J R) := by
    ext y
    exact (Finset.sum_sdiff_eq_sub (Z.mono h)).symm
  rw [he]
  exact Z.finite_tail hr _ (fun i hi =>
    lt_of_not_ge fun hh => (Finset.mem_sdiff.mp hi).2 ((Z.mem_log i R).mpr hh))

end Counts
end PrimeBands
