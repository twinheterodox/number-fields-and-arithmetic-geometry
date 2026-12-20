module

public import PeriodDimension.Padding

@[expose] public section
noncomputable section
namespace PeriodDimension
open MeasureTheory Set Submodule

variable {k : ℕ}

def under (D : Set (Fin k → ℝ)) (g : (Fin k → ℝ) → ℝ) : Set (Point k) :=
  {p | p.1 ∈ D ∧ 0 ≤ p.2 ∧ p.2 ≤ g p.1}

theorem under_compact {D : Set (Fin k → ℝ)} {g : (Fin k → ℝ) → ℝ}
    (hD : IsCompact D) (hg : ContinuousOn g D) : IsCompact (under D g) := by
  obtain ⟨b,hb⟩ := hD.bddAbove_image hg
  have h : IsClosed {p : Point k | p.1 ∈ D ∧ 0 ≤ p.2} :=
    (hD.isClosed.preimage continuous_fst).inter (isClosed_le continuous_const continuous_snd)
  have cl := h.isClosed_le continuous_snd.continuousOn
    (hg.comp continuous_fst.continuousOn (fun _ hx => hx.1))
  refine (hD.prod (isCompact_Icc (a:=(0:ℝ)) (b:=b))).of_isClosed_subset ?_ ?_
  · simpa only [under,mem_ofPred_eq,and_assoc,Function.comp_apply] using cl
  · rintro ⟨x,t⟩ ⟨hx,ht,hle⟩
    exact ⟨hx,ht,hle.trans (hb (mem_image_of_mem g hx))⟩

theorem under_measure {D : Set (Fin k → ℝ)} {g : (Fin k → ℝ) → ℝ}
    (hD : IsCompact D) (hg : ContinuousOn g D) (hn : ∀ x, 0 ≤ g x) :
    (volume (under D g)).toReal = ∫ x in D, g x := by
  have eq : (fun x => volume (Prod.mk x ⁻¹' under D g)) =
      D.indicator (fun x => ENNReal.ofReal (g x)) := by
    funext x
    by_cases hx : x ∈ D
    · have he : Prod.mk x ⁻¹' under D g = Icc 0 (g x) := by ext; simp [under,hx]
      rw [he,Real.volume_Icc,sub_zero,indicator_of_mem hx]
    · have he : Prod.mk x ⁻¹' under D g = ∅ := by ext; simp [under,hx]
      rw [he,measure_empty,indicator_of_notMem hx]
  rw [Measure.volume_eq_prod,Measure.prod_apply (under_compact hD hg).measurableSet,eq,
    lintegral_indicator hD.measurableSet, ← ofReal_integral_eq_lintegral_ofReal
      (hg.integrableOn_compact hD) (Filter.Eventually.of_forall hn),
    ENNReal.toReal_ofReal (integral_nonneg hn)]

/-- A real coefficient in simplex coordinates after pullback of a regular form. -/
def pieces (d : ℕ) : Set ℂ := {z | ∃ (k : ℕ) (D : Set (Fin k → ℝ)) (g : (Fin k → ℝ) → ℝ),
  k ≤ d ∧ IsCompact D ∧ ContinuousOn g D ∧ semi {p : Point k | p.1 ∈ D ∧ p.2 = g p.1} ∧
    z = ((∫ x in D, g x) : ℝ)}

/-- Quantifier elimination over the real algebraic numbers, used for signed subgraphs. -/
def signedGraphs : Prop :=
  ∀ k (D : Set (Fin k → ℝ)) (g : (Fin k → ℝ) → ℝ),
    semi {p : Point k | p.1 ∈ D ∧ p.2 = g p.1} →
    semi (under D (fun x => max (g x) 0)) ∧ semi (under D (fun x => max (-g x) 0))

theorem pieces_span (hq : signedGraphs) (d : ℕ) :
    pieces d ⊆ span A (compactVolumes d) := by
  rintro z ⟨k,D,g,hk,hD,hg,hs,rfl⟩
  have pos := hg.sup (continuousOn_const (c:=(0:ℝ)))
  have neg := hg.neg.sup (continuousOn_const (c:=(0:ℝ)))
  obtain ⟨hp,hn⟩ := hq k D g hs
  have term (h : (Fin k → ℝ) → ℝ) (hc : ContinuousOn h D) (he : semi (under D h))
      (hh : ∀ x, 0 ≤ h x) :
      (((∫ x in D, h x) : ℝ) : ℂ) ∈ span A (compactVolumes d) :=
    subset_span (compact_mono hk
      ⟨_,he,under_compact hD hc,by rw [under_measure hD hc hh]⟩)
  have h := Submodule.sub_mem (span A (compactVolumes d))
    (term _ pos hp (fun _ => le_max_right _ _)) (term _ neg hn (fun _ => le_max_right _ _))
  rw [← Complex.ofReal_sub,← integral_sub (pos.integrableOn_compact hD)
    (neg.integrableOn_compact hD)] at h
  simp only [Pi.neg_apply,max_zero_sub_max_neg_zero_eq_self] at h
  exact h

end PeriodDimension
