module

public import MockCoefficients.FrameTranslate
public import MockCoefficients.TranslatedLevel

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace FrameSpan
open Finset Function
open scoped Classical

open Arcs Jet Monodromy Coordinates UpperHalfPlane CongruenceSubgroup
open scoped Matrix MatrixGroups Modular ModularForm
variable {w L q k : ℕ}

theorem divide_level (hw : 0 < w) {s : Change} (hs : s ∈ Gamma (L*w)) :
    ∃ g ∈ Gamma L, Intertwines (w:ℚ)⁻¹ 0 s g := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := Gamma_mem.mp hs
  obtain ⟨a,ha⟩ := write_diagonal h₁
  obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h₂
  obtain ⟨c,hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h₃
  obtain ⟨d,hd⟩ := write_diagonal h₄
  push_cast at ha hb hc hd
  let g : Change := ⟨!![s 0 0, (L:ℤ)*b; (w:ℤ)*s 1 0, s 1 1],by
      have he := s.det_coe
      rw [Matrix.det_fin_two,hb] at he
      simp [Matrix.det_fin_two]
      linear_combination he⟩
  refine ⟨g,?_,?_⟩
  · rw [Gamma_mem]
    simp [g,ha,hc,hd]
  have hw' : (w:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hw.ne'
  simp [Intertwines,g,hb]
  repeat' apply And.intro
  all_goals field_simp

theorem local_invariant (hw : 0 < w) (hq : 0 < q) (j : ℕ)
    {F : ℂ → ℂ} (hf : Invariant (Gamma L) k F) :
    Invariant (Gamma (L*q^2*w)) k (F ∘ localMove w q j) := by
  have hw' : 0 < (w:ℚ)⁻¹ := by positivity
  let t : ℤ := 2*j
  have he : restrictH (F ∘ localMove w q j) =
      (restrictH F ∘ move one_pos ((t:ℚ)/q)) ∘ move hw' 0 := by
    funext z
    change F (localMove w q j z) =
      F (affine 1 ((t:ℚ)/q) (affine (w:ℚ)⁻¹ 0 z))
    unfold localMove affine Projection.shift t
    push_cast
    congr 1
    ring
  intro s hs
  obtain ⟨g,hg,hg'⟩ := divide_level hw hs
  rw [he,hg'.slash,invariant_translation hq t hf g hg]

end FrameSpan
end MockCoefficients
