module

public import MockCoefficients.PeakCalculus

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Jet
open Complex Projection Filter Function
open scoped ComplexConjugate Topology ContDiff Classical

open UpperHalfPlane hiding I
open Arcs Coordinates Finset
open scoped Modular ModularForm

variable {M r q w d : ℕ} {F G : ℂ → ℂ} {z : ℂ}

open scoped InnerProductSpace

theorem WithShadow.laplace (h : WithShadow r F G) (hz : z ∈ upper) :
    Jet.laplace r F z = 0 := by
  apply (laplace_zero hz).mpr
  have ht := h.iter_db 1 hz
  rw [Function.iterate_one,Nat.descFactorial_one] at ht
  rw [ht,db_shadow hz (h.shadow _ hz),factor]
  cases r with
  | zero => simp
  | succ r =>
    rw [Nat.succ_sub_one,pow_succ]
    ring

theorem cartesian (h : WithShadow r F G) (hz : z ∈ upper) :
    (z.im:ℂ)^2 * (acceleration F 1 z + acceleration F I z) =
      (r:ℂ) * z.im * (velocity F I z - I * velocity F 1 z) := by
  have hf := h.smooth z hz
  have hs := hf.isSymmSndFDerivAt (by simp)
  have hx : dz (db F) z = (acceleration F 1 z + acceleration F I z) / 4 := by
    rw [dz,diff,db,derivative_diff hf,derivative_diff hf,hs I 1]
    unfold acceleration
    ring_nf
    simp [I_sq]
    ring
  have he := h.laplace hz
  rw [Jet.laplace,hx,db,diff] at he
  unfold velocity
  linear_combination -he - (r:ℂ) * z.im * fderiv ℝ F z I * (I_sq)

theorem laplace_inner (h : WithShadow r F G) (hz : z ∈ upper) :
    z.im^2 * (⟪F z, acceleration F 1 z⟫_ℝ + ⟪F z, acceleration F I z⟫_ℝ) =
      (r:ℝ) * z.im * (⟪F z, velocity F I z⟫_ℝ - ⟪F z, I * velocity F 1 z⟫_ℝ) := by
  have he := congrArg (fun u : ℂ => ⟪F z,u⟫_ℝ) (cartesian h hz)
  rw [← inner_add_right,← inner_sub_right,← real_inner_smul_right,← real_inner_smul_right]
  simpa only [real_smul,ofReal_pow,ofReal_mul,ofReal_natCast] using he

theorem gradient_square (a b : ℝ) (u v : ℂ) :
    0 ≤ (a/2)^2 * ‖u‖^2 - a*b*⟪u,v⟫_ℝ + b^2*‖v‖^2 := by
  have h := sq_nonneg ‖(a/2) • u - b • v‖
  rw [norm_sub_sq_real,norm_smul,norm_smul,real_inner_smul_left,real_inner_smul_right,
    Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs] at h
  convert h using 1
  ring

theorem peak_impossible (h : WithShadow r F G) (hr : 0 < r) (hz : z ∈ upper)
    (C : ℝ) (hc : ‖F z‖^2 = C * z.im^r) (hn : F z ≠ 0)
    (hb : ∀ u ∈ upper, ‖F u‖^2 ≤ C * u.im^r) : False := by
  have hx := (peak_estimate 1 h.smooth hz r C hc hb).2
  obtain ⟨hv,hy⟩ := peak_estimate I h.smooth hz r C hc hb
  simp only [one_im,mul_zero] at hx
  simp only [Complex.I_im,mul_one] at hv hy
  have h₁ : 2*z.im*⟪F z, velocity F I z⟫_ℝ = r * ‖F z‖^2 := by
    rw [mul_comm 2, mul_assoc,hv,hc,show z.im^r = z.im^(r-1)*z.im by
      rw [← pow_succ,Nat.sub_add_cancel hr]]
    ring
  have h₂ : z.im^2 * (C * (r * ((↑(r-1):ℝ) * z.im^(r-1-1)))) =
      (r:ℝ) * (r-1:ℝ) * ‖F z‖^2 := by
    rw [hc,Nat.cast_sub hr,Nat.cast_one]
    rcases eq_or_lt_of_le (show 1 ≤ r from hr) with he|he
    · rw [← he]; simp
    rw [show z.im^r = z.im^(r-1-1)*z.im^2 by rw [← pow_add]; congr 1; omega]
    ring
  have hs := laplace_inner h hz
  have ha := gradient_square r z.im (F z) (I * velocity F 1 z)
  rw [norm_mul,norm_I,one_mul] at ha
  have hj := gradient_square r z.im (F z) (velocity F I z)
  have hp : 0 < (r:ℝ) * ‖F z‖^2 := mul_pos (by exact_mod_cast hr)
    (sq_pos_of_pos (norm_pos_iff.mpr hn))
  have hxy := mul_le_mul_of_nonneg_left (add_le_add hx hy) (sq_nonneg z.im)
  linarith only [ha,hj,hxy,congrArg (fun x : ℝ => (r:ℝ)*x) h₁,h₂,hs,hp]

end Jet
end MockCoefficients
