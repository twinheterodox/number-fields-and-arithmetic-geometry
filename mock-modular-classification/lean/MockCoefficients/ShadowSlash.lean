module

public import MockCoefficients.ModularBol

@[expose] public section
noncomputable section
namespace MockCoefficients
open Finset Function

namespace Jet
open Complex Projection Filter Arcs
open UpperHalfPlane hiding I
open scoped ComplexConjugate Topology ContDiff Classical Matrix MatrixGroups Modular ModularForm

variable {F G : ℂ → ℂ} {z : ℂ} {r : ℕ}

theorem db_chain (hf : DifferentiableAt ℝ F (G z)) (hg : DifferentiableAt ℂ G z) :
    db (F ∘ G) z = db F (G z) * conj (deriv G z) := by
  have he := hf.hasFDerivAt.comp z (hg.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  rw [db,diff,he.fderiv]
  change (2:ℂ)⁻¹ * (fderiv ℝ F (G z) (1 * deriv G z) +
    I * fderiv ℝ F (G z) (I * deriv G z)) = _
  rw [one_mul,split F (G z) _,split F (G z) _]
  simp only [map_mul,conj_I]
  ring_nf
  simp [I_sq]
  ring

theorem xi_db (r : ℕ) (F : ℂ → ℂ) (z : ℂ) :
    xi r F z = 2 * I * ((z.im:ℂ) ^ r)⁻¹ * conj (db F z) := by
  change _ = 2 * I * ((z.im:ℂ) ^ r)⁻¹ * conj ((2:ℂ)⁻¹ * anti F z)
  rw [xi,map_mul,map_inv₀,map_ofNat]
  ring

def cuspShadow (g : Change) (r : ℕ) (G : ℂ → ℂ) (z : ℂ) :=
  G (mob g z) / den g z ^ (r+2)

theorem cuspShadow_eq (g : Change) (r : ℕ) (G : ℂ → ℂ) :
    restrictH (cuspShadow g r G) = restrictH G ∣[((r+2:ℕ):ℤ)] g := by
  funext u
  rw [ModularForm.SL_slash_apply,zpow_neg,zpow_natCast]
  change G (mob g u) / den g u ^ (r+2) = _
  rw [mob_eq,den_eq,div_eq_mul_inv]
  rfl

theorem db_acted (g : Change) (r : ℕ) (u : ℍ)
    (hf : DifferentiableAt ℝ F (mob g u)) :
    db (acted g r F) u = den g u ^ r *
      (db F (mob g u) * conj ((den g u ^ 2)⁻¹)) := by
  have hm : HasDerivAt (mob g) ((den g u ^ 2)⁻¹) (u:ℂ) :=
    frac_deriv (det_one g) (den_ne g u)
  have hd : DifferentiableAt ℂ (fun z => den g z ^ r) (u:ℂ) :=
    (lin_deriv _ _ _).differentiableAt.pow r
  change diff I (fun z => den g z ^ r * (F ∘ mob g) z) u = _
  have he := db_chain hf hm.differentiableAt
  have ha := db_holo hd
  unfold db at he ha
  rw [diff_mul (hd.restrictScalars ℝ)
    (hf.comp _ (hm.differentiableAt.restrictScalars ℝ)),ha,zero_mul,zero_add,he,hm.deriv]

theorem xi_acted (g : Change) (r : ℕ) (u : ℍ)
    (hf : DifferentiableAt ℝ F (mob g u)) :
    xi r (acted g r F) u = xi r F (mob g u) / den g u ^ (r+2) := by
  have him : ((mob g u).im:ℂ) = (u.im:ℂ) / (conj (den g u) * den g u) := by
    rw [mob_eq,den_eq,← normSq_eq_conj_mul_self,← ofReal_div,
      ← ModularGroup.im_smul_eq_div_normSq]
    rfl
  have hn := den_ne g u
  have hc : conj (den g u) ≠ 0 := by simpa using hn
  rw [xi_db,xi_db,db_acted g r u hf,him,map_mul,map_pow,map_mul,starRingEnd_self_apply,
    div_pow,mul_pow,pow_add]
  change 2 * I * ((u.im:ℂ) ^ r)⁻¹ * _ = _
  rw [inv_div]
  field_simp

theorem WithShadow.acted (h : WithShadow r F G) (g : Change) :
    WithShadow r (Jet.acted g r F) (cuspShadow g r G) := by
  have hup (u : ℍ) : mob g u ∈ upper := by
    rw [mob_eq]
    exact (g • u : ℍ).im_pos
  constructor
  · intro z hz
    let u : ℍ := ⟨z,hz⟩
    have hp : ContDiffAt ℝ ∞ (mob g) z := frac_smooth (den_ne g u)
    exact ((lin_smooth _ _ z).pow r).mul ((h.smooth _ (hup u)).comp z hp)
  · intro z hz
    let u : ℍ := ⟨z,hz⟩
    have hp : DifferentiableAt ℂ (mob g) z :=
      (frac_deriv (det_one g) (den_ne g u)).differentiableAt
    exact ((h.holo _ (hup u)).comp z hp).div ((lin_deriv _ _ z).differentiableAt.pow _)
      (pow_ne_zero _ (den_ne g u))
  · intro z hz
    let u : ℍ := ⟨z,hz⟩
    exact (xi_acted g r u ((h.smooth _ (hup u)).differentiableAt (by simp))).trans
      (congrArg (· / den g u ^ (r+2)) (h.shadow _ (hup u)))

end Jet

end MockCoefficients
