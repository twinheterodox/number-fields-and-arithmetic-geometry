module

public import MockCoefficients.ThetaLevel

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Monodromy
open Polynomial Finset Function
open scoped Classical

open Arcs Jet CongruenceSubgroup
open OAI.NumberTheory.Transcendence.MumfordTate.CForms
open scoped Matrix MatrixGroups Modular ModularForm

variable {M r : ℕ} {Γ : Subgroup Change} {A : Change → TensorIndex r → ℂ}

open UpperHalfPlane ModularGroup

def nextSquare (z : ℂ) := thetaSquare (z+1)

def thetaCoord (z : ℂ) :=
  (thetaSquare z ^ 2 - nextSquare z ^ 2) / (16 * thetaSquare z ^ 2)

theorem next_slash : restrictH nextSquare = restrictH thetaSquare ∣[(1:ℤ)] T := by
  funext z
  rw [ModularForm.SL_slash_apply,zpow_neg,zpow_one,ModularGroup.denom_apply]
  have ht : (↑(T • z) : ℂ) = z + 1 := by
    rw [← zpow_one T,modular_T_zpow_smul,coe_vadd]
    simp [add_comm]
  simp only [restrictH,nextSquare,ht]
  simp [T]

theorem next_invariant : Invariant (Gamma 4) 1 nextSquare := by
  intro g hg
  have he := theta_level _ ((Gamma_normal 4).conj_mem g hg T)
  rw [Int.natCast_one] at he ⊢
  rw [next_slash,← SlashAction.slash_mul]
  have h := congrArg (fun f : ℍ → ℂ => f ∣[(1:ℤ)] T) he
  rw [← SlashAction.slash_mul,inv_mul_cancel_right] at h
  exact h

theorem coord_invariant : Invariant (Gamma 4) 0 thetaCoord := by
  intro g hg
  funext z
  have hb := weight_one_value (theta_level _ hg) z
  have ha := weight_one_value (next_invariant _ hg) z
  rw [ModularForm.SL_slash_apply,Int.natCast_zero,neg_zero,zpow_zero,mul_one]
  change thetaCoord (g • z : ℍ) = thetaCoord z
  rw [← mob_eq,thetaCoord,thetaCoord,hb,ha,mul_pow,mul_pow,← mul_sub,
    mul_left_comm 16, mul_div_mul_left _ _ (pow_ne_zero _ (den_ne _ _))]

theorem next_holo (z : ℂ) (hz : z ∈ upper) : DifferentiableAt ℂ nextSquare z := by
  have hz' : z+1 ∈ upper := by simpa [upper] using (show 0 < z.im from hz)
  exact (theta_square_holo _ hz').comp z (((hasDerivAt_id' z).add_const 1).differentiableAt)

theorem coord_holo {z : ℂ} (hz : z ∈ upper) (hb : thetaSquare z ≠ 0) :
    DifferentiableAt ℂ thetaCoord z := by
  have h := (theta_square_holo z hz).pow 2
  exact (h.sub ((next_holo z hz).pow 2)).div (h.const_mul 16)
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 hb))

end Monodromy
end MockCoefficients
