module

public import MockCoefficients.JointEigen

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Eigenforms
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight
open Finset Filter UpperHalfPlane
open scoped Classical ComplexConjugate ModularForm Modular
variable {r M N : ℕ}

open CongruenceSubgroup ModularForm
open scoped MatrixGroups

theorem same_diamond (f : Forms r N) (γ δ : Gamma0 N)
    (h : Gamma0Map N γ = Gamma0Map N δ) :
    (f : ℍ → ℂ) ∣[wt r] γ.val = (f : ℍ → ℂ) ∣[wt r] δ.val := by
  apply (invAt f).congr
  apply gamma1_of_gamma0 (γ * δ⁻¹).property
  change Gamma0Map N (γ * δ⁻¹) = 1
  rw [map_mul,h,← map_mul,mul_inv_cancel,map_one]

theorem diamond_inv (f : Forms r N) (γ : Gamma0 N) :
    InvAt (wt r) (Gamma1 N) ((f : ℍ → ℂ) ∣[wt r] γ.val) := by
  intro δ hδ
  let g : Gamma0 N := ⟨δ,Gamma1_in_Gamma0 N hδ⟩
  have hg : Gamma0Map N g = 1 := ((Gamma1_mem ..).mp hδ).2.1
  rw [← SlashAction.slash_mul]
  exact same_diamond f (γ*g) γ (by rw [map_mul,hg,mul_one])

variable [NeZero N]

def diamond (r : ℕ) (γ : Gamma0 N) : Module.End ℂ (Forms r N) where
  toFun f := ((of_gamma1 f).slash_SL γ.val).bundle (diamond_inv f γ)
  map_add' f g := DFunLike.coe_injective (SlashAction.add_slash _ _ (⇑f) (⇑g))
  map_smul' c f := DFunLike.coe_injective (SL_smul_slash _ _ f c)

theorem diamond_apply (f : Forms r N) (γ : Gamma0 N) :
    ⇑(diamond r γ f) = (f : ℍ → ℂ) ∣[wt r] γ.val := rfl

theorem diamond_mul (f : Forms r N) (γ δ : Gamma0 N) :
    diamond r (γ*δ) f = diamond r δ (diamond r γ f) := by
  apply DFunLike.coe_injective
  rw [diamond_apply,diamond_apply,diamond_apply,← SlashAction.slash_mul]
  rfl

theorem diamond_comm (γ δ : Gamma0 N) (f : Forms r N) :
    diamond r γ (diamond r δ f) = diamond r δ (diamond r γ f) := by
  rw [← diamond_mul,← diamond_mul]
  exact DFunLike.coe_injective (same_diamond f _ _ (by rw [map_mul,map_mul,mul_comm]))

theorem diamond_char (f : Forms r N) (hne : f ≠ 0)
    (h : ∀ γ : Gamma0 N, ∃ a : ℂ, diamond r γ f = a • f) :
    ∃ ε : DirichletCharacter ℂ N, Weight.HasCharacter r f ε := by
  have hl (u : (ZMod N)ˣ) : ∃ γ : Gamma0 N, Gamma0Map N γ = u := by
    obtain ⟨γ,hγ,he⟩ := diamond_lift _ u.isUnit
    exact ⟨⟨γ,hγ⟩,he⟩
  choose g hg using hl
  choose a ha using h
  let b (u : (ZMod N)ˣ) := a (g u)
  have he (u : (ZMod N)ˣ) (γ : Gamma0 N) (e : Gamma0Map N γ = u) :
      diamond r γ f = b u • f :=
    (DFunLike.coe_injective (same_diamond f γ (g u) (e.trans (hg u).symm))).trans (ha _)
  let χ : (ZMod N)ˣ →* ℂ := {
    toFun := b
    map_one' := by
      apply smul_left_injective ℂ hne
      beta_reduce
      rw [one_smul,← he 1 1 (by simp)]
      apply DFunLike.coe_injective
      change (f : ℍ → ℂ) ∣[wt r] (1 : SL(2, ℤ)) = _
      rw [SlashAction.slash_one]
    map_mul' := by
      intro u v
      apply smul_left_injective ℂ hne
      beta_reduce
      rw [← he (u*v) (g u * g v) (by rw [map_mul,hg,hg]; rfl),diamond_mul,ha,map_smul,ha,
        mul_smul]
      }
  refine ⟨MulChar.ofUnitHom χ.toHomUnits,fun γ hγ => ?_⟩
  let δ : Gamma0 N := ⟨γ,hγ⟩
  let u := (Gamma0Map N).toHomUnits δ
  change (f : ℍ → ℂ) ∣[wt r] γ = MulChar.ofUnitHom χ.toHomUnits (u : ZMod N) • _
  rw [MulChar.ofUnitHom_coe]
  exact congrArg (fun x : Forms r N => (x : ℍ → ℂ)) (he u δ rfl)

end Eigenforms
end MockCoefficients
