module

public import PeriodDimension.Volumes

@[expose] public section
noncomputable section
namespace PeriodDimension
open MeasureTheory MvPolynomial Set

variable {d : ℕ}

def pad (K : Set (Point d)) : Set (Point (d+1)) :=
  {p | p.1 0 ∈ Icc (0:ℝ) 1 ∧ (fun i => p.1 i.succ,p.2) ∈ K}

theorem pad_measure (K : Set (Point d)) : volume (pad K) = volume K := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => ℝ) 0
  let j : Point (d+1) ≃ᵐ ℝ × Point d :=
    (e.prodCongr (MeasurableEquiv.refl ℝ)).trans MeasurableEquiv.prodAssoc
  have hj : MeasurePreserving j := volume_preserving_prodAssoc.comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin (d+1) => ℝ) 0).prod
      (MeasurePreserving.id (volume : Measure ℝ)))
  have eq : pad K = j ⁻¹' (Icc (0:ℝ) 1 ×ˢ K) := by
    ext x
    change _ ↔ x.1 0 ∈ Icc (0:ℝ) 1 ∧ (fun i => x.1 ((0:Fin (d+1)).succAbove i),x.2) ∈ K
    simp [pad]
  rw [eq,hj.measure_preimage_emb j.measurableEmbedding, Measure.volume_eq_prod,
    Measure.prod_prod,Real.volume_Icc,sub_zero,ENNReal.ofReal_one,one_mul]

theorem semi.pad {K : Set (Point d)} (h : semi K) : semi (PeriodDimension.pad K) := by
  classical
  obtain ⟨S,hs⟩ := h
  let f := Option.map (Fin.succ (n:=d))
  let t : MvPolynomial (Option (Fin (d+1))) RealAlg := X (some 0)
  refine ⟨insert (-t) (insert (t-1) (S.image (rename f))), ?_⟩
  intro x y hx
  simp only [Finset.forall_mem_insert,Finset.forall_mem_image,map_neg,map_sub,map_one,
    neg_nonpos, sub_nonpos,aeval_rename] at hx
  have co (u : Point (d+1)) : coord u ∘ f = coord (n:=d) (fun i => u.1 i.succ, u.2) := by
    funext i; cases i <;> rfl
  simp only [t,aeval_X,co] at hx
  exact and_congr (and_congr hx.1 hx.2.1) (hs _ _ hx.2.2)

theorem pad_compact {K : Set (Point d)} (h : IsCompact K) : IsCompact (pad K) := by
  let f : ℝ × Point d → Point (d+1) := fun x => (Fin.cons x.1 x.2.1,x.2.2)
  have hc : Continuous f := by
    refine Continuous.prodMk (continuous_pi ?_) (by fun_prop)
    intro i
    cases i using Fin.cases <;> simp <;> fun_prop
  have eq : pad K = f '' (Icc (0:ℝ) 1 ×ˢ K) := by
    ext ⟨x,t⟩
    constructor
    · rintro ⟨hx,hk⟩
      refine ⟨(x 0,(fun i => x i.succ,t)), ⟨hx,hk⟩, ?_⟩
      exact Prod.ext (by funext i; cases i using Fin.cases <;> simp [f]) rfl
    · rintro ⟨⟨a,x,t⟩,⟨ha,hk⟩,he⟩
      rw [← he]
      simpa [pad,f] using And.intro ha hk
  rw [eq]
  exact (isCompact_Icc.prod h).image hc

theorem volumes_mono : Monotone volumes := by
  refine monotone_nat_of_le_succ fun n => ?_
  rintro z ⟨K,hs,hf,rfl⟩
  exact ⟨pad K,hs.pad,by rwa [pad_measure],by rw [pad_measure]⟩

theorem compact_mono : Monotone compactVolumes := by
  refine monotone_nat_of_le_succ fun n => ?_
  rintro z ⟨K,hs,hc,rfl⟩
  exact ⟨pad K,hs.pad,pad_compact hc,by rw [pad_measure]⟩

end PeriodDimension
