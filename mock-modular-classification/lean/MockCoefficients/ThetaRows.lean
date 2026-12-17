module

public import MockCoefficients.ThetaMoves
public import MockCoefficients.EvenEuclid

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

open ModularGroup

def splitParity (g : Change) :=
  ∃ a b c d : ℤ, g 0 0 = 1+4*a ∧ g 0 1 = 2*b ∧ g 1 0 = 2*c ∧ g 1 1 = 1+4*d

theorem shearU_row (k : ℤ) (g : Change) (j : Fin 2) :
    (shearU k * g) 0 j = g 0 j + 2*k*g 1 j ∧ (shearU k * g) 1 j = g 1 j := by
  rw [Matrix.SpecialLinearGroup.coe_mul]
  simp [shearU,coe_T_zpow,Matrix.mul_apply,Fin.sum_univ_two]

theorem shearL_row (k : ℤ) (g : Change) (j : Fin 2) :
    (shearL k * g) 0 j = g 0 j ∧ (shearL k * g) 1 j = g 1 j + 2*k*g 0 j := by
  rw [Matrix.SpecialLinearGroup.coe_mul]
  simp [shearL,Matrix.mul_apply,Fin.sum_univ_two,add_comm]

theorem splitParity.up {g : Change} (h : splitParity g) (k : ℤ) :
    splitParity (shearU k * g) := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd⟩ := h
  refine ⟨a+k*c,b+k*(1+4*d),c,d,?_,?_,(shearU_row _ _ _).2.trans hc,(shearU_row _ _ _).2.trans hd⟩
  · rw [(shearU_row _ _ _).1,ha,hc]
    ring
  · rw [(shearU_row _ _ _).1,hb,hd]
    ring

theorem splitParity.down {g : Change} (h : splitParity g) (k : ℤ) :
    splitParity (shearL k * g) := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd⟩ := h
  refine ⟨a,b,c+k*(1+4*a),d+k*b,(shearL_row _ _ _).1.trans ha,(shearL_row _ _ _).1.trans hb,?_,?_⟩
  · rw [(shearL_row _ _ _).2,hc,ha]
    ring
  · rw [(shearL_row _ _ _).2,hd,hb]
    ring

theorem splitParity.gamma {g : Change} (h : g ∈ Gamma 4) : splitParity g := by
  rw [CongruenceSubgroup.Gamma_mem] at h
  obtain ⟨ha,hb,hc,hd⟩ := h
  have he (x : ℤ) (hx : (x : ZMod 4) = 1) : ∃ a : ℤ, x = 1+4*a := by
    have hh : (4:ℤ) ∣ x-1 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp
      simp [hx]
    obtain ⟨a,ha⟩ := hh
    exact ⟨a,by omega⟩
  obtain ⟨a,ha⟩ := he _ ha
  obtain ⟨d,hd⟩ := he _ hd
  obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp hb
  obtain ⟨c,hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp hc
  refine ⟨a,2*b,2*c,d,ha,?_,?_,hd⟩
  · rw [hb]; norm_num; ring
  · rw [hc]; norm_num; ring

end Monodromy
end MockCoefficients
