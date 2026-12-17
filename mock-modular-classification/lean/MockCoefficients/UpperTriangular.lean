module

public import MockCoefficients.AffineCusp
public import Mathlib.RingTheory.Coprime.Lemmas

@[expose] public section
noncomputable section
namespace MockCoefficients
open Function


namespace Coordinates
open Complex Arcs
open UpperHalfPlane hiding I
open scoped Matrix MatrixGroups Modular ModularForm Classical

/-- A rational first column determines an integral cusp representative. -/
theorem kill (A C : ℚ) :
    ∃ g : Change, (g 1 0 : ℚ)*A + (g 1 1 : ℚ)*C = 0 := by
  by_cases h : C = 0
  · exact ⟨1,by simp [h]⟩
  let r := A/C
  obtain ⟨u,v,he⟩ := Rat.isCoprime_num_den r
  let g : Change := ⟨!![u,v;-(r.den:ℤ),r.num],by
    simp [Matrix.det_fin_two]
    linear_combination he⟩
  refine ⟨g,?_⟩
  have hu : (r.num : ℚ) = A / C * r.den :=
    (div_eq_iff (by exact_mod_cast r.den_ne_zero : (r.den:ℚ) ≠ 0)).mp r.num_div_den
  change ((-(r.den:ℤ):ℤ):ℚ)*A + (r.num:ℚ)*C = 0
  rw [Int.cast_neg,Int.cast_natCast,hu]
  field_simp
  ring

theorem decompose {A B C D : ℚ} (h : 0 < A*D-B*C) :
    ∃ (g : Change) (u v t : ℚ), 0 < u ∧ t ≠ 0 ∧
      (g 0 0 : ℚ)*A + (g 0 1 : ℚ)*C = t*u ∧
      (g 0 0 : ℚ)*B + (g 0 1 : ℚ)*D = t*v ∧
      (g 1 0 : ℚ)*A + (g 1 1 : ℚ)*C = 0 ∧
      (g 1 0 : ℚ)*B + (g 1 1 : ℚ)*D = t := by
  obtain ⟨g,hg⟩ := kill A C
  have hdet := g.det_coe
  rw [Matrix.det_fin_two] at hdet
  have det : (g 0 0:ℚ)*g 1 1 - (g 0 1:ℚ)*g 1 0 = 1 := by exact_mod_cast hdet
  let t := (g 1 0:ℚ)*B + (g 1 1:ℚ)*D
  let s := (g 0 0:ℚ)*A + (g 0 1:ℚ)*C
  have he : s*t = A*D-B*C := by
    unfold s t
    linear_combination (A*D-B*C)*det + ((g 0 0:ℚ)*B+(g 0 1:ℚ)*D)*hg
  have ht : t ≠ 0 := right_ne_zero_of_mul (he.trans_ne h.ne')
  refine ⟨g,s/t,((g 0 0:ℚ)*B+(g 0 1:ℚ)*D)/t, t,?_,ht,
    (mul_div_cancel₀ s ht).symm,(mul_div_cancel₀ _ ht).symm,hg,rfl⟩
  rw [← mul_div_mul_right s t ht,he,← sq]
  exact div_pos h (sq_pos_of_ne_zero ht)

end Coordinates

end MockCoefficients
