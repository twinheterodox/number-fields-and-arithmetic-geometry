module

public import PeriodDimension.SolidEleven
public import PeriodDimension.Twist

@[expose] public section
noncomputable section
namespace PeriodDimension
open MeasureTheory Set Real

theorem measure11 : volume solid11 = volume region11 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 11 => ℝ) 0
  let j : Point 11 ≃ᵐ ℝ × Point 10 :=
    (e.prodCongr (MeasurableEquiv.refl ℝ)).trans MeasurableEquiv.prodAssoc
  have hj : MeasurePreserving j := volume_preserving_prodAssoc.comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin 11 => ℝ) 0).prod
      (MeasurePreserving.id (volume : Measure ℝ)))
  have eq : solid11 = j ⁻¹' region11 := by
    ext x
    change _ ↔ (x.1 0,(fun i : Fin 10 => x.1 ((0:Fin 11).succAbove i)),x.2) ∈ region11
    simp [solid11]
  rw [eq,hj.measure_preimage_emb j.measurableEmbedding]

theorem fiber11 {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    Prod.mk t ⁻¹' region11 = under (cube 10) (top11 t) := by
  ext ⟨u,z⟩
  constructor
  · rintro ⟨_,hu,⟨hz,_⟩,he⟩
    exact ⟨hu,hz,(top_eq ht hu hz).mp he⟩
  · rintro ⟨hu,hz,he⟩
    exact ⟨Ioo_subset_Icc_self ht,hu,⟨hz,he.trans (bounded_top ht hu)⟩,(top_eq ht hu hz).mpr he⟩

theorem volume11 (hj : jacobi) : critical 10 = ((volume solid11).toReal : ℂ) := by
  let v := fun t : ℝ => volume (Prod.mk t ⁻¹' region11)
  have mv : Measurable v := measurable_measure_prodMk_left compact_region11.measurableSet
  have eq : volume solid11 = ∫⁻ t, v t := by
    rw [measure11,Measure.volume_eq_prod,Measure.prod_apply compact_region11.measurableSet]
  have hf : volume solid11 ≠ ⊤ := compact11.measure_lt_top.ne
  rw [eq] at hf
  have ind : (fun t => (v t).toReal) = (Icc (0:ℝ) 1).indicator (fun t => (v t).toReal) := by
    funext t
    by_cases h : t ∈ Icc (0:ℝ) 1
    · rw [indicator_of_mem h]
    have hem : Prod.mk t ⁻¹' region11 = ∅ := by
      exact eq_empty_of_forall_notMem (fun _ hx => h hx.1)
    simp only [indicator_of_notMem h,v,hem,measure_empty,ENNReal.toReal_zero]
  rw [hj.normalization,eq,← integral_toReal mv.aemeasurable (ae_lt_top mv hf),ind,
    integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioo]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  dsimp only [v]
  rw [fiber11 ht,under_measure (show IsCompact (cube 10) from isCompact_univ_pi (fun _ => isCompact_Icc))
    (top_cont ht) (top_nn ht),top_integral ht]

theorem critical_compact (hj : jacobi) : critical 10 ∈ compactVolumes 11 :=
  ⟨solid11,semi11,compact11,volume11 hj⟩

variable {x : Plane} {P : ℕ → Set ℂ} {D : Words}

theorem critical_minimum (hj : jacobi) (hb : brown x) (hl : levelOne x P D)
    (hc : cylinders) (R : Resolution P) : minimum 11 (critical 10) :=
  ⟨critical_compact hj,critical_lower hb hl hc R 10⟩

theorem critical_effective (hj : jacobi) (hb : brown x) (hl : levelOne x P D)
    (hc : cylinders) (R : Resolution P)
    (ht : ∀ e, 0 < e → e ≤ 10 → twistData x P e) (s : Index) :
    effective (critical s) ↔ s.val + 1 = 11 := by
  by_cases he : s.val < 10
  · exact iff_of_false (critical_exclusion hb hl hc R s he (ht _ (by omega) (by omega))) (by omega)
  have hs : s = 10 := Fin.ext (by change s.val = 10; omega)
  subst s
  exact iff_of_true ⟨11,compact_le _ (critical_compact hj)⟩ rfl

end PeriodDimension
