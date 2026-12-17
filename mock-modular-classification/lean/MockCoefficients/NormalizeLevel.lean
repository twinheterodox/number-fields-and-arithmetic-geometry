module

public import MockCoefficients.PolarDescent

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Arithmetic

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve
open UpperHalfPlane ModularForm CongruenceSubgroup MatrixGroups LaurentSeries
open scoped Classical ModularForm Modular Manifold
open Arcs
variable {N : ℕ} [NeZero N] {k : ℤ} {f g : ℍ → ℂ}

open Jet Coordinates Filter Function
open scoped ContDiff Topology

variable {M r : ℕ} {F G : ℂ → ℂ}

def dilate (M : ℕ) (F : ℂ → ℂ) (z : ℂ) := F (M*z)
def newShadow (M r : ℕ) (G : ℂ → ℂ) (z : ℂ) := (M:ℂ)^(r+1) * G (M*z)

theorem dilate_upper (hM : 0 < M) {z : ℂ} (hz : z ∈ upper) : (M:ℂ)*z ∈ upper := by
  change 0 < ((M:ℂ)*z).im
  simpa using mul_pos (show 0 < (M:ℝ) by exact_mod_cast hM) (show 0 < z.im from hz)

theorem dilate_move (hM : 0 < M) (F : ℂ → ℂ) :
    restrictH (dilate M F) =
      restrictH F ∘ move (a := M) (by exact_mod_cast hM) 0 := by
  funext z
  simp [dilate,restrictH,move,affine]

theorem dilate_invariant (h : Maass M r F G) :
    ∀ γ ∈ Gamma1 (M^2), restrictH (dilate M F) ∣[-(r:ℤ)] γ = restrictH (dilate M F) := by
  rw [dilate_move h.level]
  exact invariant_dilation h.level h.invariant

theorem dilate_smooth (hM : 0 < M) (h : WithShadow r F G) :
    WithShadow r (dilate M F) (newShadow M r G) := by
  constructor
  · intro z hz
    exact (h.smooth _ (dilate_upper hM hz)).comp z (contDiffAt_const.mul contDiffAt_id)
  · intro z hz
    exact differentiableAt_const _ |>.mul ((h.holo _ (dilate_upper hM hz)).comp z
      (differentiableAt_const _ |>.mul differentiableAt_id))
  · intro z hz
    have hm : 0 < (M:ℝ) := by exact_mod_cast hM
    have hs := (h.smooth _ (dilate_upper hM hz)).differentiableAt (by simp)
    have hd := xi_dilation (F := F) (z := z) r hm (by simpa only [Complex.ofReal_natCast] using hs)
    simp only [Complex.ofReal_natCast,h.shadow _ (dilate_upper hM hz)] at hd
    exact hd

theorem dilate_vanishes (h : Maass M r F G) (s : Change) :
    IsZeroAtImInfty (restrictH (newShadow M r G) ∣[((r+2:ℕ):ℤ)] s) := by
  have he : restrictH (newShadow M r G) = (M:ℂ)^(r+1) • restrictH (dilate M G) := rfl
  rw [he,dilate_move h.level,SL_smul_slash]
  obtain ⟨g,u,v,t,hu,_,ha⟩ := slash_affine ((r+2:ℕ):ℤ) s
    (a := M) (by exact_mod_cast h.level) 0
  have hz : Tendsto (restrictH G ∣[((r+2:ℕ):ℤ)] g⁻¹) atImInfty (𝓝 0) := h.vanishes _
  have ht := ((hz.comp (move_tendsto hu v)).const_mul
    ((t:ℂ)^(-((r+2:ℕ):ℤ)))).const_mul ((M:ℂ)^(r+1))
  simp only [mul_zero] at ht
  apply ht.congr'
  exact .of_forall fun z => congrArg ((M:ℂ)^(r+1) * ·) (ha _ z).symm

theorem dilate_maass (h : Maass M r F G) :
    Maass (M^2) r (dilate M F) (newShadow M r G) := by
  refine ⟨dilate_smooth h.level h.toWithShadow,pow_pos h.level _,?_,?_,dilate_vanishes h⟩
  · exact fun γ hγ => dilate_invariant h γ (Modular.gamma_le_gamma1 _ hγ)
  rw [dilate_move h.level]
  exact h.growth.change le_top _ _

theorem bol_scaled (h : Maass M r F G) {z : ℂ} (hz : z ∈ upper) :
    bol r (dilate M F) z = (M:ℂ)^(r+1) * bol r F (M*z) := by
  have hi (j : ℕ) (u : ℂ) (hu : u ∈ upper) :
      dz^[j] (dilate M F) u = (M:ℂ)^j * dz^[j] F (M*u) := by
    induction j generalizing u with
    | zero => simp [dilate]
    | succ j ih =>
      let φ := fun v : ℂ => (M:ℂ)*v
      have he : dz^[j] (dilate M F) =ᶠ[𝓝 u] fun v => (M:ℂ)^j * (dz^[j] F ∘ φ) v :=
        (upper_open.eventually_mem hu).mono ih
      have hd : HasDerivAt φ (M:ℂ) u := by
        simpa only [mul_one] using (hasDerivAt_id' u).const_mul (M:ℂ)
      have hf : DifferentiableAt ℝ (dz^[j] F) (φ u) :=
        (iter_smooth (h.smooth _ (dilate_upper h.level hu)) j).differentiableAt (by simp)
      rw [iterate_succ_apply',iterate_succ_apply' dz j F]
      refine (diff_congr he (-Complex.I)).trans ?_
      rw [diff_const_mul (hf.comp u (hd.differentiableAt.restrictScalars ℝ))]
      change (M:ℂ)^j * dz (dz^[j] F ∘ φ) u = _
      rw [chain hf hd.differentiableAt,dz_holo hd.differentiableAt,hd.deriv,pow_succ]
      unfold φ
      ring
  rw [bol,bol,hi _ _ hz,mul_div_assoc]

end Arithmetic
end MockCoefficients
