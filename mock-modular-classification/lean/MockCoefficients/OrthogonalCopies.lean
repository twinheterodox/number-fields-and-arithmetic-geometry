module

public import MockCoefficients.CopyActions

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
variable [NeZero N] {ε : DirichletCharacter ℂ N} {p : ℕ}

theorem pair_adj (g : Forms r N) {f : Forms r N} (hf : Weight.HasCharacter r f ε)
    (hp : p.Prime) (hc : p.Coprime N) :
    pairing (wt r) g (ε p • ((f : ℍ → ℂ) ∣[wt r] Vmat p)) =
      pairing (wt r) g ((f : ℍ → ℂ) ∣[wt r] adj p) := by
  obtain ⟨γ,hγ,e⟩ := adj_slash hf hp.pos hc
  have h := pairing_slash_SL (of_gamma1 g) ((of_gamma1 f).slash (adj p)) γ
  rwa [e,invAt g γ hγ] at h

theorem pair_hecke (g : Forms r N) {f : Forms r N} (hf : Weight.HasCharacter r f ε)
    (hp : p.Prime) (hc : p.Coprime N) :
    pairing (wt r) g (op r ε p f) =
      (p + 1 : ℂ) * pairing (wt r) g ((f : ℍ → ℂ) ∣[wt r] adj p) := by
  have t (b : ℕ) :
      pairing (wt r) g (((f : ℍ → ℂ) ∣[wt r] adj p) ∣[wt r] Umat b) =
        pairing (wt r) g ((f : ℍ → ℂ) ∣[wt r] adj p) := by
    have e := pairing_slash_U (of_gamma1 g) ((of_gamma1 f).slash (adj p)) (b : ℤ)
    rwa [(invAt g).slash_U_int, Int.cast_natCast] at e
  rw [op_prime _ _ hp,map_add,map_sum,pair_adj g hf hp hc]
  simp_rw [t]
  rw [sum_const,card_range,nsmul_eq_mul,add_mul,one_mul]

def residual (r N : ℕ) [NeZero N] : Submodule ℂ (Forms r N) where
  carrier := {f | ∀ i : Copy r N, pairing (wt r) i.liftForm f = 0}
  zero_mem' i := map_zero (pairing (wt r) i.liftForm)
  add_mem' := by
    intro f g hf hg i
    exact (map_add (pairing (wt r) i.liftForm) (⇑f) (⇑g)).trans
      (by rw [hf i,hg i,add_zero])
  smul_mem' := by
    intro a f hf i
    exact (map_smul (pairing (wt r) i.liftForm) a (⇑f)).trans (by rw [hf i,smul_zero])

theorem residual_diamond (γ : Gamma0 N) (f : Forms r N) (hf : f ∈ residual r N) :
    diamond r γ f ∈ residual r N := by
  intro i
  have he := pairing_slash_SL (of_gamma1 i.liftForm) (of_gamma1 f) γ.val
  rw [i.hasChar _ γ.property,hf i,LinearMap.map_smulₛₗ, LinearMap.smul_apply] at he
  have hu : IsUnit (γ.val 1 1 : ZMod N) := (Gamma0Map N).toHomUnits γ |>.isUnit
  have hne : i.character (γ.val 1 1) ≠ 0 := (MulChar.apply_ne_zero_iff ..).mpr hu
  exact (smul_eq_zero.mp he).resolve_left ((map_ne_zero _).mpr hne)

theorem residual_hecke {f : Forms r N} (hf : f ∈ residual r N)
    (hχ : Weight.HasCharacter r f ε) (hp : p.Prime) (hc : p.Coprime N) :
    hχ.transform p ∈ residual r N := by
  intro i
  have h := pair_hecke f i.hasChar hp hc
  rw [i.good_op hp hc,map_smul,pairing_symm_zero (hf i),smul_zero,
      ← pair_adj f i.hasChar hp hc,map_smul,smul_eq_mul] at h
  have hne : i.character p ≠ 0 :=
    (MulChar.apply_ne_zero_iff ..).mpr ((ZMod.isUnit_iff_coprime ..).mpr hc)
  have hz := (mul_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left
    (by exact_mod_cast (Nat.succ_ne_zero p) : (p:ℂ)+1 ≠ 0))).resolve_left hne
  rw [Weight.HasCharacter.coe_transform,pair_hecke i.liftForm hχ hp hc,
    pairing_adjoint (of_gamma1 i.liftForm) (of_gamma1 f) hp.pos,pairing_symm_zero hz,mul_zero]

end Eigenforms
end MockCoefficients
