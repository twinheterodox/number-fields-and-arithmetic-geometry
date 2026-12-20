module

public import PeriodDimension.Brown
public import PeriodDimension.Forms

@[expose] public section
noncomputable section
namespace PeriodDimension
open Real IntermediateField Submodule Set

variable {x : Plane} {P : ℕ → Set ℂ} {D W : Words}

theorem brown.factor (h : brown x) (K : IntermediateField A ℂ) (hp : (π:ℂ) ∈ K)
    (s : Index) : ∃ c : K, c ≠ 0 ∧ critical s = (c:ℂ) * x (side s) := by
  obtain ⟨b,hb,he⟩ := h.scaled s
  have hn : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  have hn' : (⟨π,hp⟩ : K) ≠ 0 := by
    intro e
    exact hn (congrArg Subtype.val e)
  refine ⟨algebraMap A K b / (⟨π,hp⟩ : K)^(10-s.val),
    div_ne_zero ((map_ne_zero_iff _ (algebraMap A K).injective).mpr hb) (pow_ne_zero _ hn'),?_⟩
  change critical s = (b:ℂ) / (π:ℂ)^(10-s.val) * x (side s)
  rw [div_mul_eq_mul_div,eq_div_iff (pow_ne_zero _ hn),mul_comm]
  exact he

theorem critical_field (h : brown x) (hq : signedGraphs)
    (hc : ∀ i, x i ∈ span A (pieces 11)) (s : Index) : critical s ∈ volumeField 11 := by
  obtain ⟨c,_,he⟩ := h.factor (volumeField 11) (pi_mem (volumes_mono (by decide))) s
  have hsub : compactVolumes 11 ⊆ volumeField 11 :=
    (compact_le _).trans (subset_adjoin A _)
  rw [he]
  exact (volumeField 11).mul_mem c.property (span_in_field _ hsub
    (span_le.mpr (pieces_span hq _) (hc (side s))))

def levelOne (x : Plane) (P : ℕ → Set ℂ) (D : Words) : Prop :=
  x ≠ 0 ∧ ∀ s : Finset ℂ, (s : Set ℂ) ⊆ P 10 ∪ curves D →
    ∃ (m p : ℕ) (O : Orbit x s m p 0), O.T.hodge 10 ∧ O.T.graded ∧ O.T.full

theorem levelOne.column (hl : levelOne x P D) (hc : cylinders) (R : Resolution P)
    (h : chen W D) : AlgebraicIndependent (adjoin A (volumes 10 ∪ curves W)) x := by
  have ho : finiteOrbits 10 (P 10 ∪ curves D) x := by
    intro s hs
    obtain ⟨m,p,O,hw,hg,hf⟩ := hl.2 s hs
    obtain ⟨he,hr⟩ := hf.roots
    refine ⟨m,p,0,O,he,hr,?_,hw.weights,hg.flag⟩
    obtain ⟨b,c,z,hz⟩ := he
    rw [Subsingleton.elim z 0] at hz
    exact ⟨E,⟨b,c,hz⟩,Or.inr (Or.inl (by simp [E]))⟩
  exact ((ho.moves hl.1).restrict (lower_field hc R h 10)).independent

theorem descend {K : Type} [Field K] [Algebra K ℂ] {y : Plane}
    (h : AlgebraicIndependent (algebraicClosure K ℂ) y) : AlgebraicIndependent K y :=
  h.restrictScalars (algebraMap K (algebraicClosure K ℂ)).injective

theorem critical_parity (hb : brown x) (hl : levelOne x P D) (hc : cylinders)
    (R : Resolution P) (h : chen W D) (s t : Index) :
    AlgebraicIndependent (enlarged 10 W) ![critical s,critical t] ↔
      (s.val+1) % 2 ≠ (t.val+1) % 2 := by
  let K := adjoin A (volumes 10 ∪ curves W)
  have hp : (π:ℂ) ∈ K := subset_adjoin A _ (Or.inl (volumes_mono (by decide : 1 ≤ 10)
    (by simpa using compact_le 1 (pi_compact 1))))
  have he : AlgebraicIndependent K ![critical s,critical t] ↔ side s ≠ side t := by
    refine (scale_iff (x:=![x (side s),x (side t)]) ?_).trans
      (indexed_pair (hl.column hc R h) _ _)
    intro i
    fin_cases i
    · exact hb.factor K hp s
    · exact hb.factor K hp t
  have hn : side s ≠ side t ↔ (s.val+1)%2 ≠ (t.val+1)%2 := by
    simp only [ne_eq,Fin.ext_iff,side]
    omega
  rw [← hn,← he]
  change AlgebraicIndependent (algebraicClosure K ℂ) _ ↔ _
  exact ⟨fun hi => descend (K:=K) hi,
    fun hi => hi.algebraicClosure⟩

end PeriodDimension
