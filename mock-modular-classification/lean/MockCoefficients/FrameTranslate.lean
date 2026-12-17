module

public import MockCoefficients.FrameSeries
public import MockCoefficients.Translate

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace FrameSpan
open Finset Function
open scoped Classical

open Arcs Jet Monodromy Minors UpperHalfPlane PowerSeries
variable {w : ℕ} {f : PowerSeries ℂ} {F : ℂ → ℂ}

def localMove (w q j : ℕ) (z : ℂ) := z / w + (Projection.shift 2 q j : ℂ)

theorem local_upper (hw : 0 < w) (q j : ℕ) (z : ℍ) : localMove w q j z ∈ upper := by
  change 0 < (localMove w q j z).im
  rw [localMove,Complex.add_im,Complex.ofReal_im,add_zero,← Complex.ofReal_natCast,
    Complex.div_ofReal_im]
  exact div_pos z.im_pos (by positivity)

theorem moved_param (w : ℕ) (q j : ℕ) (z : ℍ) :
    Periodic.qParam 2 (localMove w q j z) = commonParam w z * Projection.root q ^ j := by
  rw [localMove,Projection.moved (by norm_num : (0:ℝ) < 2)]
  congr 1
  rw [commonParam,Periodic.qParam,Periodic.qParam]
  push_cast
  congr 1
  ring

theorem moved_series (hw : 0 < w) (q j : ℕ)
    (he : Expands (RingHom.id ℂ) param f (restrictH F)) :
    Represents w 0 (moved q j f) (restrictH (F ∘ localMove w q j)) := by
  intro z
  let u : ℍ := ⟨localMove w q j z,local_upper hw q j z⟩
  simp only [pow_zero,one_mul]
  have ht : param u = commonParam w z * Projection.root q ^ j := moved_param w q j z
  refine (he u).congr_fun ?_
  intro n
  rw [ht,moved,coeff_rescale,mul_pow]
  simp only [RingHom.id_apply]
  ring

theorem moved_P (hw : 0 < w) (q j : ℕ) :
    Represents w 0 (moved q j P) (restrictH (denFun ∘ localMove w q j)) :=
  moved_series hw q j (den_expands (RingHom.id ℂ))

theorem moved_Q (hw : 0 < w) (q j : ℕ) :
    Represents w 0 (moved q j Q) (restrictH (numFun ∘ localMove w q j)) :=
  moved_series hw q j (numerator_expands (RingHom.id ℂ))

theorem moved_zero (q : ℕ) (f : PowerSeries ℂ) : moved q 0 f = f := by
  rw [moved,pow_zero,rescale_one]
  rfl

end FrameSpan
end MockCoefficients
