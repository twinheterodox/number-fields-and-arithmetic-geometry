module

public import MockCoefficients.FrameClass
public import MockCoefficients.MaassCusps

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace FrameSpan
open Finset Function
open scoped Classical

open Arcs Jet Wronskian Monodromy UpperHalfPlane CongruenceSubgroup ModularGroup
open scoped Matrix MatrixGroups Modular ModularForm
variable {N b k : ℕ} {f : ℂ → ℂ}

def pole (N b : ℕ) := (2*N)*(b+1)

theorem pole_norm (hN : 0 < N) (b : ℕ) (z : ℍ) :
    ‖commonParam N z‖ ^ (pole N b) * rate (-((b:ℝ)+1)) z = 1 := by
  rw [norm_common,pole]
  push_cast
  rw [mul_div_cancel_left₀ _ (by positivity : (2:ℝ)*N ≠ 0),rate,rate,← Real.exp_add,
    show -2*Real.pi*((b:ℝ)+1)*z.im + -2*Real.pi*(-((b:ℝ)+1))*z.im = 0 by ring,Real.exp_zero]

theorem set_strip (hN : 0 < N) (z : ℍ) :
    ∃ t : ℤ, (2*N:ℤ) ∣ t ∧ |(ModularGroup.T ^ t • z : ℍ).re| ≤ 2*N := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  let m := ⌊z.re/(2*N)⌋
  have hl : (m:ℝ)*(2*N) ≤ z.re :=
    (le_div_iff₀ (by positivity)).mp (Int.floor_le _)
  have hu : z.re < ((m:ℝ)+1)*(2*N) :=
    (div_lt_iff₀ (by positivity)).mp (Int.lt_floor_add_one _)
  refine ⟨-((2:ℤ)*N*m),?_,?_⟩
  · exact dvd_neg.mpr (dvd_mul_right _ _)
  rw [re_T_zpow_smul]
  push_cast
  apply abs_le.mpr
  constructor <;> linarith

theorem shifted_parameter (N : ℕ) (t : ℤ) (z : ℍ) (ht : (2*N:ℤ) ∣ t)
    (hN : 0 < N) : commonParam N (ModularGroup.T ^ t • z) = commonParam N z := by
  obtain ⟨m,rfl⟩ := ht
  rw [commonParam,commonParam,modular_T_zpow_smul,coe_vadd]
  have hp : Periodic (Periodic.qParam (2*N)) ((↑(2*(N:ℝ)):ℂ)) :=
    fun z => shift_param (by positivity) z
  have he := hp.zsmul m (z:ℂ)
  simp only [zsmul_eq_mul] at he
  convert he using 2
  push_cast
  ring

end FrameSpan
end MockCoefficients
