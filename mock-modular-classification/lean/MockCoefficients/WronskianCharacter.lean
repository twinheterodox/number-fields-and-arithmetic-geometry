module

public import MockCoefficients.WronskianModular
public import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Wronskian
open Finset Function
open scoped Classical

open Arcs Matrix ModularGroup
open scoped Matrix MatrixGroups Modular ModularForm

theorem S_four : S ^ 4 = 1 := by decide

theorem ST_six : (S*T) ^ 6 = 1 := by decide

theorem character_power (χ : Change →* ℂ) (g : Change) : χ g ^ 12 = 1 := by
  have hS : χ S ^ 12 = 1 := by
    rw [← map_pow,show S ^ 12 = (S^4)^3 from pow_mul S 4 3,S_four,one_pow,map_one]
  have hT : χ T ^ 12 = 1 := by
    have he : χ (S*T) ^ 12 = 1 := by
      rw [← map_pow,show (S*T)^12 = ((S*T)^6)^2 from pow_mul _ 6 2,ST_six,one_pow,map_one]
    rwa [map_mul,mul_pow,hS,one_mul] at he
  have hg : g ∈ Subgroup.closure {S,T} := by simp [SpecialLinearGroup.SL2Z_generators]
  induction hg using Subgroup.closure_induction with
  | one => rw [map_one,one_pow]
  | mem a ha =>
    rcases Set.mem_insert_iff.mp ha with rfl|ht
    · exact hS
    · rw [Set.mem_singleton_iff.mp ht]
      exact hT
  | mul a b _ _ ha hb => rw [map_mul,mul_pow,ha,hb,one_mul]
  | inv a _ ha =>
    have he : χ (a⁻¹*a) ^ 12 = 1 := by rw [inv_mul_cancel,map_one,one_pow]
    rwa [map_mul,mul_pow,ha,mul_one] at he

theorem character_of_factors {k : ℤ} {F : UpperHalfPlane → ℂ} (hne : F ≠ 0)
    (c : Change → ℂ) (hc : ∀ g, F ∣[k] g = c g • F) :
    ∀ g, c g ^ 12 = 1 := by
  have h₁ : c 1 = 1 := by
    apply smul_left_injective ℂ hne
    dsimp only
    rw [← hc,SlashAction.slash_one,one_smul]
  have h₂ (a b : Change) : c (a*b) = c a * c b := by
    apply smul_left_injective ℂ hne
    dsimp only
    rw [← hc,SlashAction.slash_mul,hc,ModularForm.SL_smul_slash,hc,mul_smul]
  exact character_power ⟨⟨c,h₁⟩,h₂⟩

end Wronskian
end MockCoefficients
