module
public import Poisson
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

@[expose] public section
noncomputable section
namespace PrimeBands
open Real MeasureTheory Filter Set

namespace Inputs

variable (F : Inputs)

def curve : Curve where
  product := F.E.product
  positive := fun x _ => F.E.product_pos x
  normal := fun q => F.C * (q:ℝ)^F.rank
  norm_pos := fun q h => mul_pos F.pos (by positivity)
  constant := shift F.E
  step := steps F.c
  start := by simp [steps]
  trace := F.E.trace
  jump p hp := by
    have h := hp.two_le
    have he : Finset.Icc 2 p = insert p (Finset.Icc 2 (p-1)) := by
      ext n; simp only [Finset.mem_insert,Finset.mem_Icc]; omega
    rw [steps,steps,he,Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
      add_sub_cancel_right,F.euler.prime p hp]
  C := F.C
  rank := F.rank
  C_pos := F.pos
  normal_eq := fun _ => rfl
  product_meas := F.E.product_measurable

theorem spectrum : ∃ S : Spectrum F.curve, F.ordinates.counts.Series S.U ∧ 0 ≤ S.A := by
  obtain ⟨U,hu⟩ := F.ordinates.counts.series_exists
  obtain ⟨K,hk,h⟩ := LocalData.comparison F.pos hu F.integrated F.euler F.classicalCoeff
    F.rankin F.pnt F.rankinPnt F.qualitative
  obtain ⟨A,ha,hb⟩ := hu.unit
  exact ⟨⟨U,hu.1,F.integrated.signs hu rfl rfl,A,K,hk,hb,h⟩,hu,ha⟩

end Inputs

/-- Proposition 7. The center may be any return with the indicated
mean-square budget. The implicit constant is uniform in q, T and I. -/
theorem translated_product (F : Inputs) :
    ∃ U : ℝ → ℝ, Measurable U ∧
    (∃ A : ℝ, 0 ≤ A ∧ ∀ x ≥ (1:ℝ), UnitBound
      (fun y => U y - truncation F.γ (F.ordinates.J x) y) (A*x^2/exp x)) ∧
    ∀ D ≥ (0:ℝ), ∃ B : ℝ, 0 ≤ B ∧ ∀ T : ℝ, 0 < T → 1 ≤ log T →
      ∀ q : ℕ, 2*T ≤ q →
      (∀ a : ℝ, SqBound (fun t => U (q+t) - U t) a (a+1) (D * eps T^2)) →
      ∀ a b : ℝ, -log T ≤ a → b ≤ log T → b-a ≤ 1 →
        SqBound (fun t => translated F.E.product F.C F.rank q t - (U t + F.rank*t))
          a b (B * eps T^2) := by
  obtain ⟨S,hu,ha⟩ := F.spectrum
  refine ⟨S.U,hu.1,⟨_,F.ordinates.counts.tailConstant_nonneg,hu.2⟩,fun D hd =>
    ⟨transferConstant S.A D S.K F.rank,by unfold transferConstant; positivity,?_⟩⟩
  intro T ht ht' q hq hrec
  have hunit : UnitBound (fun t => S.U (q+t) - S.U t) (D * eps T^2) := by
    intro a b hab
    have hs : Ioc a b ⊆ Ioc a (a+1) := Ioc_subset_Ioc le_rfl (by linarith)
    obtain ⟨hi,hb⟩ := hrec a
    exact ⟨hi.mono_set hs,(setIntegral_mono_set hi
      (Eventually.of_forall fun t => sq_nonneg _) (Eventually.of_forall hs)).trans hb⟩
  exact proposition_seven F.E.product_measurable S.measurable (fun x _ => F.E.product_pos x)
    F.pos S.K_nonneg S.shape S.bound hunit ht ht' hq

/-- Theorem 10. -/
theorem dyadic_means (F : Inputs) : MeanLaw F.R F.γ :=
  LocalData.mean_theorem F.ordinates.counts F.pos F.integrated F.euler F.classicalCoeff
    F.rankin F.pnt F.rankinPnt F.qualitative

end PrimeBands
