module
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Tactic.FunProp

@[expose] public section
noncomputable section
namespace PeriodDimension
open MeasureTheory Set Real

def f (x : ℝ) := 4/(1+x^2)
def cube (n : ℕ) : Set (Fin n → ℝ) := univ.pi (fun _ => Icc 0 1)
def height {n : ℕ} (x : Fin n → ℝ) := ∏ i, f (x i)
def solid (n : ℕ) : Set ((Fin n → ℝ) × ℝ) :=
  {p | p.1 ∈ cube n ∧ p.2 ∈ Icc 0 (height p.1)}

-- proofs
private theorem cont {n : ℕ} : Continuous (height (n:=n)) := by
  have hf : Continuous f :=
    continuous_const.div (continuous_const.add (continuous_id.pow 2)) (by intro x; change 1+x^2 ≠ (0:ℝ); positivity)
  exact continuous_finsetProd _ (fun i _ => hf.comp (continuous_apply i))

private theorem cc (n : ℕ) : IsCompact (cube n) := isCompact_univ_pi (fun _ => isCompact_Icc)

private theorem nn {n : ℕ} (x : Fin n → ℝ) : 0 ≤ height x :=
  Finset.prod_nonneg fun i _ => by unfold f; positivity

theorem unit_integral : (∫ x in Icc (0:ℝ) 1, f x) = π := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
  have he : f = fun x : ℝ => 4 * (1/(1+x^2)) := by funext x; simp [f,div_eq_mul_inv]
  rw [he,intervalIntegral.integral_const_mul,integral_one_div_one_add_sq,arctan_one,arctan_zero]
  ring

theorem product_integral (n : ℕ) :
    (∫ x in cube n, height x) = π^n := by
  unfold cube height
  rw [volume_pi, Measure.restrict_pi_pi,integral_fintype_prod_eq_pow,unit_integral,Fintype.card_fin]

/-- Explicit description by polynomial inequalities in n+1 real coordinates. -/
theorem polynomial_region {n : ℕ} (x : Fin n → ℝ) (z : ℝ) :
    (x,z) ∈ solid n ↔ (∀ i, x i ∈ Icc (0:ℝ) 1) ∧ 0 ≤ z ∧
      z * (∏ i, (1 + (x i)^2)) ≤ 4^n := by
  have pos : 0 < ∏ i, (1 + (x i)^2) := Finset.prod_pos (fun _ _ => by positivity)
  simp [solid,cube,height,f,Finset.prod_div_distrib,le_div_iff₀ pos,Pi.le_def,forall_and]

theorem compact_solid (n : ℕ) : IsCompact (solid n) := by
  have hcl : IsClosed (solid n) :=
    ((cc n).isClosed.preimage continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le continuous_snd (cont.comp continuous_fst)))
  apply ((cc n).prod (isCompact_Icc (a:=(0:ℝ)) (b:=4^n))).of_isClosed_subset hcl
  rintro ⟨x,z⟩ ⟨hx,hz,h⟩
  refine ⟨hx,hz,h.trans ?_⟩
  calc
    height x ≤ ∏ _i : Fin n, (4:ℝ) := by
      apply Finset.prod_le_prod₀
      · intro i _; unfold f; positivity
      intro i _
      exact div_le_self (by norm_num) (by nlinarith [sq_nonneg (x i)])
    _ = _ := by simp

theorem exact_volume (n : ℕ) : volume (solid n) = ENNReal.ofReal (π^n) := by
  have hm := (cc n).measurableSet
  have hv : IntegrableOn height (cube n) := cont.continuousOn.integrableOn_compact (cc n)
  have eq : (fun x : Fin n → ℝ => volume (Prod.mk x ⁻¹' solid n)) =
      (cube n).indicator (fun x => ENNReal.ofReal (height x)) := by
    funext x
    by_cases hx : x ∈ cube n
    · have he : Prod.mk x ⁻¹' solid n = Icc 0 (height x) := by ext; simp [solid,hx]
      rw [he,Real.volume_Icc,sub_zero,indicator_of_mem hx]
    · have he : Prod.mk x ⁻¹' solid n = ∅ := by ext; simp [solid,hx]
      rw [he,measure_empty,indicator_of_notMem hx]
  rw [Measure.volume_eq_prod,Measure.prod_apply (compact_solid n).measurableSet,eq,
    lintegral_indicator hm,← ofReal_integral_eq_lintegral_ofReal hv
      (Filter.Eventually.of_forall nn),product_integral]

/-- A nonzero character of weight n cannot be interpolated by weights
0 through d on an infinite set of scalars unless n is at most d. -/
theorem weight_obstruction {K : Type} [Field K] (n d : ℕ) (p : Polynomial K)
    (hd : p.natDegree ≤ d) (h : Set.Infinite {x : K | p.eval x = x^n}) :
    n ≤ d := by
  have he : p = Polynomial.X^n := Polynomial.eq_of_infinite_eval_eq _ _ (by simpa using h)
  simpa [he] using hd

/-- Reduction of the minimality assertion. V m x records realizability as a
volume in dimension m. The slicing and period orbit argument supplying
the bounded-weight identity is an explicit arithmetic input. -/
theorem least_dimension {K : Type} [Field K] (n : ℕ) (V : ℕ → ℝ → Prop)
    (realize : ∀ t : ℝ, 0 ≤ t → volume (solid n) = ENNReal.ofReal t → V (n+1) t)
    (orbit : ∀ d : ℕ, V (d+1) (π^n) → ∃ p : Polynomial K,
      p.natDegree ≤ d ∧ Set.Infinite {x : K | p.eval x = x^n}) :
    IsLeast {m : ℕ | 0 < m ∧ V m (π^n)} (n+1) := by
  refine ⟨⟨Nat.succ_pos n,realize _ (pow_nonneg pi_pos.le n) (exact_volume n)⟩,?_⟩
  rintro (_|d) ⟨hm,hv⟩
  · exact (lt_irrefl _ hm).elim
  obtain ⟨p,hd,h⟩ := orbit d hv
  exact Nat.succ_le_succ (weight_obstruction n d p hd h)

end PeriodDimension
