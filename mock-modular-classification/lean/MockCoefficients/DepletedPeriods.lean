module

public import MockCoefficients.DepletedObstruction
public import MockCoefficients.RowPrimitive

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


open Jet Coordinates Projection Filter Monodromy
variable {M r w d q : ℕ} {F G : ℂ → ℂ} {a : ℕ → ℂ}

theorem first_coeff_pos (w d : ℕ) (a : ℕ → ℂ) (n : ℕ) :
    inverseBolCoeff w d 0 a (n+d) = integralPos w d a n := by
  simp [inverseBolCoeff,integralPos,mul_comm]

theorem first_coeff_neg (w d : ℕ) (a : ℕ → ℂ) {n : ℕ} (hn : n ≤ d) :
    inverseBolCoeff w d 0 a (d-n) = integralNeg w d a n := by
  rw [inverseBolCoeff,integralNeg,ite_eq_left hn,Nat.cast_sub hn,zero_add,pow_one,
    Complex.ofReal_natCast,sub_right_comm,sub_self,zero_sub,mul_comm]

theorem depleted_independent (h : Maass M r F G) (c : CuspData w d F G)
    (hg : restrictH G ≠ 0) :
    ∀ᶠ q : ℕ in atTop, ∃ H,
      FourierAt w d H (inverseBolCoeff w d 0 (deplete d q (multiplied w d r F G))) ∧
      ∀ (N : ℕ) [NeZero N],
      ∀ (Γ : Subgroup Change), Gamma N ≤ Γ → Γ ≤ Gamma (M*q^2) →
      ∀ B z, FrameAt Γ B z → IndependentAt Γ B H z := by
  filter_upwards [depleted_shadow_ne h.toWithShadow c hg,eventually_gt_atTop 0] with q hu hq
  have he := depleted_series h.toWithShadow c hq
  obtain ⟨H,hh,hH⟩ := first_primitive he (by unfold deplete; exact ite_eq_left (show d ≡ d [MOD q] from rfl))
  refine ⟨H,hh,?_⟩
  intro L hL Γ hΓ hi B z hb
  have hm := depleted_form h w hq
  have hk : Maass L r (F - project w q 0 F) (G - projectedShadow w q 0 G) :=
    ⟨hm.toWithShadow,NeZero.pos _,fun g hL => hm.invariant g (hi (hΓ hL)),hm.growth,hm.vanishes⟩
  refine independence (r := r) hΓ ?_ ?_ ?_ hH hb
  · exact fun u hz => ((he.holo hz).const_smul Jet.scale).differentiableWithinAt
  · intro g hγ
    exact (ModularForm.SL_smul_slash _ g (restrictH _) Jet.scale).trans
      (congrArg (Jet.scale • ·) (hm.bol_invariant g (hi hγ)))
  · rw [map_smul]
    exact smul_ne_zero scale_ne (mt
      (hk.holClass_iff hΓ (fun g hγ => hm.invariant g (hi hγ))).mp hu)

end Arithmetic
end MockCoefficients
