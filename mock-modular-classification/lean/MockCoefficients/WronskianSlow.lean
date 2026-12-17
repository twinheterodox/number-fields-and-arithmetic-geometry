module

public import MockCoefficients.WronskianGrowth
public import MockCoefficients.Reduction

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Wronskian
open Finset Function
open scoped Classical

open Arcs Jet UpperHalfPlane
open scoped Matrix MatrixGroups Modular ModularForm
variable {F G : ℍ → ℂ}

theorem Slow.dom (h : Slow F) (hle : ∀ z : ℍ, 1 ≤ z.im → ‖G z‖ ≤ ‖F z‖) :
    Slow G := fun x hx => (h x hx).dom hle

theorem Slow.norm (h : Slow F) : Slow (fun z => (‖F z‖:ℂ)) :=
  h.dom (fun _ _ => by simp)

theorem slow_height : Slow (fun z => (z.im:ℂ)) := by
  intro x hx R
  have hp : 0 < -2*Real.pi*x := by
    rw [neg_mul,neg_mul,neg_pos]
    exact mul_neg_of_pos_of_neg (by positivity) hx
  refine ⟨(-2*Real.pi*x)⁻¹,0,fun z _ _ => ?_⟩
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos z.im_pos,rate,le_inv_mul_iff₀ hp]
  linarith [Real.add_one_le_exp (-2*Real.pi*x*z.im)]

theorem slow_z : Slow (fun z : ℍ => (z:ℂ)) := by
  have h : OnStrips 0 (fun z => (z.re:ℂ)) := fun R =>
    ⟨R,0,fun z _ hz => by simpa [rate] using hz⟩
  have he : (fun z : ℍ => (z:ℂ)) = fun z => (z.re:ℂ) + Complex.I * (z.im:ℂ) := by
    funext z
    rw [mul_comm]
    exact (Complex.re_add_im _).symm
  rw [he]
  exact (slow_bounded h).add (slow_height.scale _)

theorem slow_den (g : Change) : Slow (fun z => den g z) :=
  (slow_z.scale _).add (slow_const _)

theorem lower_den (g : Change) (z : ℍ) (hz : 1 ≤ z.im) :
    1 ≤ ‖den g z‖ := by
  rw [den_eq]
  by_cases hc : g 1 0 = 0
  · have hd : g 1 1 ≠ 0 := by
      intro he
      have h := g.det_coe
      rw [Matrix.det_fin_two,hc,he] at h
      norm_num at h
    rw [ModularGroup.denom_apply,hc,Int.cast_zero,zero_mul,zero_add,Complex.norm_intCast]
    exact abs_int_ge hd
  · exact hz.trans (c_lower ⟨g,hc⟩ z)

theorem slow_inv (g : Change) : Slow (fun z => (den g z)⁻¹) := by
  apply (slow_const 1).dom
  intro z hz
  rw [norm_one,norm_inv]
  exact inv_le_one_of_one_le₀ (lower_den g z hz)

theorem Slow.deriv {f : ℂ → ℂ} (h : Slow (restrictH f)) (ha : AnalyticOnNhd ℂ f upper) :
    Slow (restrictH (deriv f)) := fun x hx => (h x hx).deriv ha

end Wronskian
end MockCoefficients
