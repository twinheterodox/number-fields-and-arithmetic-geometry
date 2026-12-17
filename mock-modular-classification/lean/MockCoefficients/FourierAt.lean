module

public import MockCoefficients.FourierDiff

@[expose] public section
noncomputable section
namespace MockCoefficients
open Finset Function

namespace Jet
open Complex Projection Filter Arcs
open UpperHalfPlane hiding I
open scoped ComplexConjugate Topology ContDiff Classical Matrix MatrixGroups Modular ModularForm

open scoped Manifold
variable {w : ℝ} {F : ℂ → ℂ} {a : ℕ → ℂ} {z : ℂ} {d : ℕ}

theorem shift_param (hw : 0 < w) (z : ℂ) :
    Periodic.qParam w (z+w) = Periodic.qParam w z := by
  rw [Periodic.qParam,Periodic.qParam,mul_add,add_div,mul_div_cancel_right₀ _
    (ofReal_ne_zero.mpr hw.ne'),exp_add,exp_two_pi_mul_I,mul_one]

theorem restrict_period (h : ∀ z ∈ upper, F (z+w) = F z) :
    Periodic (restrictH F ∘ ofComplex) (w:ℂ) := by
  intro u
  by_cases hu : 0 < u.im
  · rw [comp_ofComplex_of_im_pos _ _ (by simpa using hu),comp_ofComplex_of_im_pos _ _ hu]
    exact h _ hu
  exact comp_ofComplex_of_im_le_zero _ _ _ (by simpa using not_lt.mp hu) (not_lt.mp hu)

theorem restrict_holo (h : ∀ z ∈ upper, DifferentiableAt ℂ F z) :
    MDiff (restrictH F) := by
  intro u
  apply UpperHalfPlane.mdifferentiableAt_iff.mpr
  apply (h u u.im_pos).congr_of_eventuallyEq
  filter_upwards [upper_open.eventually_mem (show (u:ℂ) ∈ upper from u.im_pos)] with x hx
  rw [comp_ofComplex_of_im_pos _ _ hx]
  rfl

theorem QSeries.period (h : QSeries w F a) (hz : z ∈ upper) : F (z+w) = F z := by
  have hu : 0 < z.im := hz
  have hs := h.sum (z+w) (by change 0 < (z+w).im; simpa using hu)
  simp only [shift_param h.pos] at hs
  exact hs.unique (h.sum z hz)

theorem QSeries.atH (h : QSeries w F a) (u : ℍ) :
    HasSum (fun n => a n • Periodic.qParam w u ^ n) (restrictH F u) :=
  h.sum _ u.im_pos

theorem QSeries.bound (h : QSeries w F a) :
    IsBoundedAtImInfty (restrictH F) :=
  isBoundedAtImInfty_of_hasSum_qExpansion h.pos h.atH

/-- Fourier modes are numbered from -d, so the zero mode is a d. -/
def FourierAt (w : ℝ) (d : ℕ) (F : ℂ → ℂ) (a : ℕ → ℂ) :=
  QSeries w (fun u => Periodic.qParam w u ^ d * F u) a

theorem FourierAt.expansion (h : FourierAt w d F a) :
    Expansion w d (restrictH F) := by
  unfold FourierAt at h
  exact ⟨h.pos,restrict_period (F := fun u => Periodic.qParam w u ^ d * F u)
    (w := w) (fun _ hz => h.period hz),
    restrict_holo (F := fun u => Periodic.qParam w u ^ d * F u) (fun _ hz => h.holo hz),h.bound⟩

theorem FourierAt.coeff (h : FourierAt w d F a) (n : ℕ) :
    entry w d (restrictH F) n = a n := by
  have ha := h.expansion.analytic
  unfold FourierAt at h
  let C : ContinuousMap ℍ ℂ := ⟨clear w d (restrictH F), (FourierAt.expansion h).hol.continuous⟩
  exact (qExpansion_coeff_unique C (c := a) h.pos ha h.atH n).symm

theorem of_expansion (h : Expansion w d (restrictH F)) :
    FourierAt w d F (entry w d (restrictH F)) := by
  refine ⟨h.width, fun u hu => ?_⟩
  exact hasSum_qExpansion h.width h.per h.hol h.bdd ⟨u,hu⟩

theorem FourierAt.holo (h : FourierAt w d F a) (hz : z ∈ upper) :
    DifferentiableAt ℂ F z := by
  have hd := h.expansion.holomorphic
  apply (UpperHalfPlane.mdifferentiableAt_iff.mp (hd ⟨z,hz⟩)).congr_of_eventuallyEq
  filter_upwards [upper_open.eventually_mem hz] with x hx
  rw [comp_ofComplex_of_im_pos _ _ hx]
  rfl

theorem FourierAt.derivative (h : FourierAt w d F a) :
    FourierAt w d (dz F) (fun n => (frequency w n - frequency w d) * a n) := by
  refine ⟨h.expansion.width,fun z hz => ?_⟩
  have hf := h.holo hz
  unfold FourierAt at h
  have hd := h.derivative.sum z hz
  have hp := (mode_deriv w d z).mul hf.hasDerivAt
  erw [dz_holo hp.differentiableAt,hp.deriv] at hd
  have hs := hd.sub ((h.sum z hz).mul_left (frequency w d))
  rw [dz_holo hf]
  convert hs using 1
  · funext n
    ring
  · ring

theorem FourierAt.iter (h : FourierAt w d F a) (j : ℕ) :
    FourierAt w d (dz^[j] F) (fun n => (frequency w n - frequency w d)^j * a n) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [iterate_succ_apply']
    simpa only [pow_succ',mul_assoc] using ih.derivative

theorem FourierAt.bol (h : FourierAt w d F a) (r : ℕ) :
    FourierAt w d (Jet.bol r F) (fun n => (((n:ℂ)-d)/w)^(r+1) * a n) := by
  have hi := h.iter (r+1)
  refine ⟨h.expansion.width,fun z hz => ?_⟩
  unfold FourierAt at hi
  have hs := (hi.sum z hz).div_const (scale^(r+1))
  convert hs using 1
  · funext n
    rw [frequency,frequency,← mul_sub, mul_pow,div_pow,div_pow]
    have hn := scale_ne
    have hw : (w:ℂ) ≠ 0 := ofReal_ne_zero.mpr hi.pos.ne'
    field_simp
  · unfold Jet.bol
    ring

theorem FourierAt.bol_const (h : FourierAt w d F a) (r : ℕ) :
    entry w d (restrictH (Jet.bol r F)) d = 0 := by
  rw [(h.bol r).coeff]
  simp

end Jet

end MockCoefficients
