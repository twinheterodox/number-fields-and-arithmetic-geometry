module

public import MockCoefficients.FrameSeries

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace FrameSpan
open Finset Function
open scoped Classical

open Arcs Jet Monodromy Minors UpperHalfPlane PowerSeries
variable {w h : ℕ} {f : PowerSeries ℂ} {F : ℂ → ℂ}

def slope (w : ℕ) := (Jet.scale / ((2*(w:ℝ):ℝ):ℂ))⁻¹
def delta (w : ℕ) (F : ℂ → ℂ) (z : ℂ) := slope w * deriv F z

def shifted (h : ℕ) (f : PowerSeries ℂ) := euler f - h * f

theorem slope_inv (hw : 0 < w) :
    slope w * (Jet.scale / ((2*(w:ℝ):ℝ):ℂ)) = 1 :=
  inv_mul_cancel₀ (div_ne_zero Jet.scale_ne (Complex.ofReal_ne_zero.mpr (by positivity)))

theorem Represents.fourier (hF : Represents w h f (restrictH F)) (hw : 0 < w) :
    FourierAt (2*w) h F (fun n => PowerSeries.coeff n f) :=
  ⟨by positivity,fun z hz => hF ⟨z,hz⟩⟩

theorem Represents.euler (hF : Represents w 0 f (restrictH F)) (hw : 0 < w) :
    Represents w 0 (Monodromy.euler f) (restrictH (delta w F)) := by
  have hs : QSeries (2*w) F (fun n => PowerSeries.coeff n f) := by
    simpa only [FourierAt,pow_zero,one_mul] using hF.fourier hw
  intro z
  have he := (hs.derivative.sum _ z.im_pos).mul_left (slope w)
  rw [dz_holo (hs.holo z.im_pos)] at he
  simp only [pow_zero,one_mul,restrictH,delta]
  refine he.congr_fun ?_
  intro n
  simp only [commonParam,Monodromy.euler,PowerSeries.coeff_mk,RingHom.id_apply,
    Jet.frequency,mul_assoc]
  rw [← mul_assoc (slope w),slope_inv hw,one_mul]

theorem shifted_delta (hw : 0 < w) (h : ℕ) (F : ℂ → ℂ)
    (hd : ∀ z ∈ upper, DifferentiableAt ℂ F z) (z : ℍ) :
    delta w (fun u => Periodic.qParam (2*w) u ^ h * F u) z -
      h * (Periodic.qParam (2*w) z ^ h * F z) =
        Periodic.qParam (2*w) z ^ h * delta w F z := by
  have he := (mode_deriv (2*w) h z).mul (hd _ z.im_pos).hasDerivAt
  rw [delta,show (fun u => Periodic.qParam (2*w) u ^ h * F u) = ((fun u => Periodic.qParam (2*w) u ^ h) * F) from rfl,he.deriv,Jet.frequency,delta]
  linear_combination (h:ℂ) * Periodic.qParam (2*w) z ^ h * F z * slope_inv hw

theorem Represents.shifted (hF : Represents w h f (restrictH F)) (hw : 0 < w) :
    Represents w h (FrameSpan.shifted h f) (restrictH (delta w F)) := by
  let G := fun u => Periodic.qParam (2*w) u ^ h * F u
  have hh : Represents w 0 f (restrictH G) := by
    intro z
    simp only [pow_zero,one_mul]
    exact hF z
  have ht := (hh.euler hw).sub ((represents_nat w h).mul hh)
  intro z
  have he := ht z
  simp only [pow_zero,one_mul,restrictH,G,shifted_delta hw h F
    (fun _ hz => (hF.fourier hw).holo hz)] at he
  exact he

end FrameSpan
end MockCoefficients
