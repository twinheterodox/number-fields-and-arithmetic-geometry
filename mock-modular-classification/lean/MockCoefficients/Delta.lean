module

public import MockCoefficients.Single

@[expose] public section
noncomputable section
namespace MockCoefficients
open Finset Function


open IntermediateField
namespace Delta

variable {K E : IntermediateField ℚ ℂ} {w p v : Plane} {a b c u z : ℂ}

theorem recover (h : wedge w v ≠ 0) :
    p = (wedge w p / wedge w v) • v - slope w p v • w := by
  ext <;> simp only [slope, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul] <;> field_simp <;> unfold wedge <;> ring

def over (E : IntermediateField ℚ ℂ) (p : Plane) := p.1 ∈ E ∧ p.2 ∈ E

theorem over.det (hw : over E w) (hv : over E v) : wedge w v ∈ E :=
  E.sub_mem (E.mul_mem hw.1 hv.2) (E.mul_mem hw.2 hv.1)

theorem over.motion (hw : over E w) (he : K ≤ E) (C : K × K × K × K) :
    over E (betti C w) :=
  ⟨E.add_mem (E.mul_mem (he C.1.property) hw.1) (E.mul_mem (he C.2.1.property) hw.2),
   E.add_mem (E.mul_mem (he C.2.2.1.property) hw.1) (E.mul_mem (he C.2.2.2.property) hw.2)⟩

theorem recover_iff (hw : over E w) (hv : over E v)
    (hd : wedge w p ∈ E) (h : wedge w v ≠ 0) :
    over E p ↔ slope w p v ∈ E := by
  constructor
  · exact fun hp => E.div_mem (E.neg_mem (hp.det hv)) (hw.det hv)
  · intro hs
    have hc := E.div_mem hd (hw.det hv)
    rw [recover (p := p) h]
    exact ⟨E.sub_mem (E.mul_mem hc hv.1) (E.mul_mem hs hw.1),
      E.sub_mem (E.mul_mem hc hv.2) (E.mul_mem hs hw.2)⟩

theorem unit_iff (h : c ∈ E) (hn : c ≠ 0) : c * z ∈ E ↔ z ∈ E :=
  ⟨fun hz => by simpa [hn] using E.div_mem hz h, E.mul_mem h⟩

/-- Opposite-parity Betti coordinates of the first column are scalar multiples
of the two critical values. Any affine coefficient detecting the slope
recovers the second column. -/
theorem field (C : K × K × K × K) (h : wedge w (betti C w) ≠ 0)
    (hd : wedge w p ∈ K) (hu : u ∈ K) (hnu : u ≠ 0)
    {v : ℂ} (hv : v ∈ K) (hnv : v ≠ 0) {L₁ L₂ : ℂ}
    (h₁ : w.1 = u * L₁) (h₂ : w.2 = v * L₂)
    (hb : b ∈ K) (hc : c ∈ K) (hnc : c ≠ 0)
    (ha : a = b + c * slope w p (betti C w)) :
    K ⊔ adjoin ℚ ({w.1,w.2,p.1,p.2} : Set ℂ) = K ⊔ adjoin ℚ ({L₁,L₂,a} : Set ℂ) := by
  have key (E : IntermediateField ℚ ℂ) :
      (K ⊔ adjoin ℚ ({w.1,w.2,p.1,p.2} : Set ℂ) ≤ E) ↔
      (K ⊔ adjoin ℚ ({L₁,L₂,a} : Set ℂ) ≤ E) := by
    simp only [sup_le_iff, adjoin_le_iff, Set.insert_subset_iff, Set.singleton_subset_iff,
      SetLike.mem_coe]
    refine and_congr_right fun he => ?_
    rw [← and_assoc, ← @and_assoc (L₁ ∈ E) (L₂ ∈ E) (a ∈ E)]
    have hw : over E w ↔ L₁ ∈ E ∧ L₂ ∈ E := by
      rw [over, h₁, h₂, unit_iff (he hu) hnu, unit_iff (he hv) hnv]
    rw [← hw]
    exact and_congr_right fun hw' =>
      (recover_iff hw' (over.motion hw' he C) (he hd) h).trans
        (affine_generators (he hb) (he hc) hnc ha).symm
  exact le_antisymm ((key _).mpr le_rfl) ((key _).mp le_rfl)

theorem three {L : Bool → ℂ} (hl : AlgebraicIndependent E L)
    (ht : Transcendental (generated E L) z)
    (hb : b ∈ E) (hc : c ∈ E) (hn : c ≠ 0) (ha : a = b + c*z) :
    AlgebraicIndependent E (fun i : Option Bool => i.elim a L) := by
  rw [hl.option_iff_transcendental, ← IntermediateField.transcendental_adjoin_iff, ha]
  have he : E ≤ generated E L := le_sup_left
  have h := transcendental_affine (he hb) (he hc) hn ht
  rw [generated, ← restrictScalars_adjoin_eq_sup] at h
  exact h

end Delta

end MockCoefficients
