module

public import MockCoefficients.FrameTranslate
public import MockCoefficients.WronskianThetaGrowth

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace FrameSpan
open Finset Function
open scoped Classical

open Arcs Jet Monodromy Wronskian UpperHalfPlane
open scoped Matrix MatrixGroups Modular ModularForm
variable {w : ℕ}

theorem slow_majorant (g : Change) (w : ℕ) :
    Slow (fun z => (↑(2*(1+(w:ℝ)*‖den g z‖^2):ℝ):ℂ)) := by
  have h := ((slow_const 1).add (((slow_den g).norm.pow 2).scale (w:ℂ))).scale 2
  push_cast
  exact h

theorem translate_size (hw : 0 < w) (g : Change) (q j : ℕ) (t : ℝ) (z : ℍ)
    (hz : 1 ≤ z.im) :
    ‖jacobiTheta (localMove w q j (g • z : ℍ) + t)‖ ≤
      2*(1+(w:ℝ)*‖den g z‖^2) := by
  let u : ℍ := ⟨_,show localMove w q j (g • z : ℍ) + t ∈ upper by
    change 0 < (_ + (t:ℂ)).im
    rw [Complex.add_im,Complex.ofReal_im,add_zero]
    exact local_upper hw _ _ _⟩
  have hu : u.im = (g • z : ℍ).im / w := by
    change (localMove w q j (g • z : ℍ) + t).im = _
    rw [localMove,Complex.add_im,Complex.ofReal_im,add_zero,Complex.add_im,Complex.ofReal_im,
      add_zero,← Complex.ofReal_natCast,Complex.div_ofReal_im]
    rfl
  apply (theta_size u).trans
  rw [hu,inv_div,ModularGroup.im_smul_eq_div_normSq,Complex.normSq_eq_norm_sq,
    den_eq,div_div_eq_mul_div]
  gcongr
  exact div_le_self (by positivity) hz

theorem slow_translate (hw : 0 < w) (g : Change) (q j : ℕ) (t : ℝ) :
    Slow (fun z => jacobiTheta (localMove w q j (g • z : ℍ) + t)) := by
  apply (slow_majorant g w).dom
  intro z hz
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity :
    0 ≤ 2*(1+(w:ℝ)*‖den g z‖^2))]
  exact translate_size hw g q j t z hz

end FrameSpan
end MockCoefficients
