module

public import MockCoefficients.ThetaRows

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

theorem splitParity.base {g : Change} (h : splitParity g) (hz : g 1 0 = 0) :
    g ∈ fixes (restrictH thetaSquare) := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd⟩ := h
  have he := g.det_coe
  rw [Matrix.det_fin_two,hz,mul_zero,sub_zero] at he
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' he with ⟨hu,hv⟩|⟨hu,hv⟩
  · have hg : g = shearU b := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [shearU,coe_T_zpow,hu,hv,hz,hb]
    exact hg.symm ▸ shearU_mem b
  · omega

theorem splitParity.reduce {g : Change} (h : splitParity g) (hz : g 1 0 ≠ 0) :
    ∃ p ∈ fixes (restrictH thetaSquare), splitParity (p*g) ∧
      ((p*g) 0 0).natAbs + ((p*g) 1 0).natAbs < (g 0 0).natAbs + (g 1 0).natAbs := by
  have hpar : g 0 0 % 2 = 1 ∧ g 1 0 % 2 = 0 := by
    obtain ⟨a,b,c,d,ha,hb,hc,hd⟩ := h
    omega
  rcases le_total (g 0 0).natAbs (g 1 0).natAbs with he|he
  · obtain ⟨k,hk⟩ := short (g 1 0) (g 0 0) (by omega) (by omega)
    refine ⟨shearL k,shearL_mem k,h.down k,?_⟩
    rw [(shearL_row _ _ _).1,(shearL_row _ _ _).2]
    omega
  · obtain ⟨k,hk⟩ := short (g 0 0) (g 1 0) hz (by omega)
    refine ⟨shearU k,shearU_mem k,h.up k,?_⟩
    rw [(shearU_row _ _ _).1,(shearU_row _ _ _).2]
    omega

theorem splitParity.fixes_theta (g : Change) (h : splitParity g) :
    g ∈ fixes (restrictH thetaSquare) := by
  induction g using WellFounded.induction
      (measure (fun g : Change => (g 0 0).natAbs + (g 1 0).natAbs)).wf with
  | h g ih =>
    by_cases hz : g 1 0 = 0
    · exact h.base hz
    obtain ⟨p,hp,he,hlt⟩ := h.reduce hz
    have hx := ih _ hlt he
    simpa using (fixes (restrictH thetaSquare)).mul_mem
      ((fixes (restrictH thetaSquare)).inv_mem hp) hx

theorem theta_level : Invariant (Gamma 4) 1 thetaSquare :=
  fun _ hg => (splitParity.gamma hg).fixes_theta

end Monodromy
end MockCoefficients
