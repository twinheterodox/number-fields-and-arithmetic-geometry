module

public import MockCoefficients.DiamondSpace
public import Mathlib.NumberTheory.DirichletCharacter.Basic

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Eigenforms
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight
open Finset Filter UpperHalfPlane
open scoped Classical ComplexConjugate ModularForm Modular
variable {r M N : ℕ}

open CongruenceSubgroup ModularForm Matrix
open scoped MatrixGroups

namespace Copy

def character (i : Copy r N) : DirichletCharacter ℂ N :=
  DirichletCharacter.changeLevel ((dvd_mul_right ..).trans i.dvd) i.f.eps

theorem char_eval (i : Copy r N) {x : ZMod N} (hx : IsUnit x) :
    i.character x = i.f.eps (ZMod.cast x) := by
  obtain ⟨u,rfl⟩ := hx
  exact DirichletCharacter.changeLevel_eq_cast_of_dvd _ _ u

variable [NeZero N] (i : Copy r N)

theorem factor {γ : SL(2, ℤ)} (h : γ ∈ Gamma0 N) :
    ∃ δ ∈ Gamma0 i.f.level, Vmat i.d * qsl γ = qsl δ * Vmat i.d ∧ δ 1 1 = γ 1 1 := by
  obtain ⟨x,hx⟩ := gamma0_dvd (gamma0_le i.dvd h)
  obtain ⟨δ,e,hd⟩ := factor_qsl (γ 0 0) (i.d * γ 0 1) (i.f.level * x) (γ 1 1)
    (det_mul_qsl (Vmat i.d) γ) (by
      rw [Units.val_mul, val_V i.pos, val_qsl, mul_fin_two, mul_fin_two,hx]
      push_cast
      apply congr_two <;> ring)
  refine ⟨δ,Gamma0_mem.mpr ?_,e,?_⟩ <;> rw [hd] <;> simp

theorem hasChar : Weight.HasCharacter r i.liftForm i.character := by
  intro γ hγ
  have hu : IsUnit (γ 1 1 : ZMod N) := (Gamma0Map N).toHomUnits ⟨γ,hγ⟩ |>.isUnit
  obtain ⟨δ,hδ,e,hd⟩ := i.factor hγ
  rw [i.lift_eq,SL_smul_slash,degenerate,← slash_qsl,← SlashAction.slash_mul,e,
    SlashAction.slash_mul,slash_qsl,i.f.diamond _ hδ,rat_smul_slash (pos_V i.pos),hd,
    i.char_eval hu,ZMod.cast_intCast ((dvd_mul_right ..).trans i.dvd),smul_comm]

theorem good_op {p : ℕ} (hp : p.Prime) (hc : p.Coprime N) :
    op r i.character p i.liftForm = i.f.a p • (i.liftForm : ℍ → ℂ) := by
  have hpd := hc.of_dvd_right i.divides
  have hχ : i.character p = i.f.eps p := by
    rw [i.char_eval ((ZMod.isUnit_iff_coprime ..).mpr hc),
      ZMod.cast_natCast ((dvd_mul_right ..).trans i.dvd)]
  apply (op_eigen_iff (hasQ i.liftForm) hp.pos _).mpr
  intro n
  rw [heckeCoeff_prime _ _ (neb_one ..) hp,neb,hχ,i.fourier,i.fourier,i.fourier]
  by_cases h : i.d ∣ n
  · obtain ⟨k,rfl⟩ := h
    rw [mul_left_comm p,ite_eq_left (dvd_mul_right ..),ite_eq_left (dvd_mul_right ..),
      Nat.mul_div_cancel_left _ i.pos,Nat.mul_div_cancel_left _ i.pos,
      i.f.prime_coeff hp]
    simp only [hpd.dvd_mul_left]
    split
    next hpk =>
      rw [Nat.mul_div_assoc _ hpk,ite_eq_left (dvd_mul_right ..),Nat.mul_div_cancel_left _ i.pos]
    rfl
  · rw [ite_eq_right (mt hpd.symm.dvd_mul_left.mp h),ite_eq_right h]
    split
    next hn => rw [ite_eq_right (fun h' => h (h'.trans (Nat.div_dvd_of_dvd hn)))]; ring
    ring

end Copy

end Eigenforms
end MockCoefficients
