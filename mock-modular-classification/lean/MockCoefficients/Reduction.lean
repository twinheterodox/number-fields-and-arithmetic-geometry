module

public import MockCoefficients.Fundamental

@[expose] public section
noncomputable section
namespace MockCoefficients
open Function


namespace Arcs
open Complex Filter MeasureTheory Set
open UpperHalfPlane hiding I
open scoped Matrix Modular MatrixGroups ModularForm Topology Classical

variable {H : ℂ → ℂ} {k : ℕ}

theorem abs_int_ge {c : ℤ} (h : c ≠ 0) : 1 ≤ |(c:ℝ)| := by
  exact_mod_cast Int.one_le_abs h

theorem c_lower (g : Chart) (z : ℍ) : z.im ≤ ‖UpperHalfPlane.denom g.val z‖ := by
  have hu := abs_im_le_norm (UpperHalfPlane.denom g.val z)
  refine le_trans ?_ hu
  rw [ModularGroup.denom_apply,add_im,mul_im, intCast_im,intCast_im,intCast_re,
    zero_mul,add_zero,add_zero,abs_mul,abs_of_pos (show 0 < (z:ℂ).im from z.im_pos)]
  exact le_mul_of_one_le_left z.im_pos.le (abs_int_ge g.property)

theorem change_ne {g : Change} {z : ℍ} (hz : z.im < 1/2) (h : g • z ∈ ModularGroup.fd) :
    g 1 0 ≠ 0 := by
  have he := ModularGroup.three_le_four_mul_im_sq_of_mem_fd h
  have ht : 1/2 < (g • z).im := by nlinarith [(g • z).im_pos]
  intro hc
  have hd : g 1 1 ≠ 0 := by
    intro e
    have hf := g.det_coe
    rw [Matrix.det_fin_two,hc,e] at hf
    norm_num at hf
  have hu : (g • z).im ≤ z.im := by
    rw [ModularGroup.im_smul_eq_div_normSq,ModularGroup.denom_apply,hc,Int.cast_zero,
      zero_mul,zero_add,normSq_eq_norm_sq]
    apply div_le_self z.im_pos.le
    apply one_le_pow₀
    simpa using abs_int_ge hd
  exact ht.not_ge (hu.trans hz.le)

namespace CuspData
variable (D : CuspData k H)

theorem im_chart (g : Chart) (x y : ℝ) (hy : 0 < y) :
    (g.val • point x y hy).im = D.data.altitude g x y := by
  rw [ModularGroup.im_smul_eq_div_normSq,point_im,Charts.altitude,ModularGroup.denom_apply]
  congr 1
  change normSq ((g.val 1 0 : ℂ) * ((x:ℂ) + y * I) + (g.val 1 1 : ℂ)) =
    (g.val 1 0 : ℝ)^2 * ((x - (-(g.val 1 1:ℝ) / (g.val 1 0:ℝ)))^2 + y^2)
  simp [normSq_apply]
  have h₀ : (g.val 1 0:ℝ) ≠ 0 := by exact_mod_cast g.property
  field_simp
  ring

theorem envelope : ∃ M, 0 ≤ M ∧ D.data.Envelope k M H := by
  obtain ⟨M,hM,hb⟩ := D.uniform
  refine ⟨M,hM,?_⟩
  intro y hy hy' x
  let z := point x y hy
  obtain ⟨g,hg⟩ := ModularGroup.exists_smul_mem_fd z
  have hz : z.im = y := point_im x y hy
  let j : Chart := ⟨g,change_ne (hz.trans_lt hy') hg⟩
  refine ⟨j,?_⟩
  have ht := hb g _ hg
  rw [trim,atCusp_apply,norm_mul,norm_mul,norm_pow,norm_exp] at ht
  have he : (I * (D.μ g:ℂ) * (↑(g • z):ℂ)).re = -(D.μ g * (g • z).im) := by
    simp [mul_re,mul_im]
  rw [he,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)] at ht
  rw [← D.im_chart j x y hy,mul_comm]
  exact le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hy.le (hz.symm.trans_le (c_lower j z)) k) (norm_nonneg _)) ht

end CuspData
end Arcs

end MockCoefficients
