module

public import MockCoefficients.ResidualEigen

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Eigenforms
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight
open Finset Filter UpperHalfPlane
open scoped Classical ComplexConjugate ModularForm Modular
variable {r M N : ℕ}

open OAI.NumberTheory.Transcendence.MixedTate
variable [NeZero N]

theorem no_residual (hn : ∀ f ∈ residual r N, IsNew r N f) :
    residual r N = ⊥ := by
  by_contra h
  obtain ⟨f,hf,hne,ε,hχ,he⟩ := residual_eigen h
  have h₁ := first_nonzero hne (hn f hf) hχ he
  let a := (coeff f 1)⁻¹
  let g : Forms r N := a • f
  have hg := (residual r N).smul_mem a hf
  have hχg : Weight.HasCharacter r g ε := hχ.smul a
  have hnorm : coeff g 1 = 1 := (coeff_smul _ _ _).trans (inv_mul_cancel₀ h₁)
  have hhecke : Weight.Hecke r ε (coeff g) := by
    apply eigen_good g hχg hnorm (hn g hg)
    filter_upwards [eventually_coprime (NeZero.pos N)] with p hc hp
    obtain ⟨z,hz⟩ := he ⟨p,hp,hc hp⟩
    obtain ⟨L,hL⟩ := on_forms r N p
    have heq : hχg.transform p = z • g := by
      rw [← hL _ _ hχg]
      unfold g
      rw [map_smul,hL _ _ hχ,hz,smul_comm]
    exact ⟨z,congrArg (fun u : Forms r N => (u : ℍ → ℂ)) heq⟩
  let u : Weight.Newform r := ⟨N,NeZero.pos N,g,ε,hnorm,hχg,hhecke,hn g hg⟩
  let i : Copy r N := ⟨u,1,by change N*1 ∣ N; simp⟩
  have hi : (i.liftForm : ℍ → ℂ) = g := by
    rw [i.lift_eq]
    change (((1:ℕ):ℂ)^(wt r - 1))⁻¹ • degenerate r 1 g = _
    rw [degenerate_one,Nat.cast_one,one_zpow,inv_one,one_smul]
  have hp : pairing (wt r) i.liftForm g = 0 := hg i
  rw [hi] at hp
  exact u.ne_zero (pairing_definite (of_gamma1 g) hp)

theorem copies_span (hn : ∀ f ∈ residual r N, IsNew r N f) :
    Submodule.span ℂ (Set.range (fun i : Copy r N => i.liftForm)) = ⊤ := by
  have : FiniteDimensional ℂ (Forms r N) := Elliptic.finiteDim_CuspForm _ _
  have : Finite (Copy r N) := (Copy.independent r N).finite
  let := Fintype.ofFinite (Copy r N)
  let L : Forms r N →ₗ[ℂ] (Copy r N → ℂ) :=
    LinearMap.pi fun i => (pairing (wt r) i.liftForm).comp (coeLinear _ _)
  have hk : LinearMap.ker L = residual r N := by
    ext f
    rw [LinearMap.mem_ker,funext_iff]
    rfl
  have hinj := LinearMap.ker_eq_bot.mp (hk.trans (no_residual hn))
  apply Submodule.eq_top_of_finrank_eq
  apply le_antisymm (Submodule.finrank_le _)
  have h := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi] at h
  rw [finrank_span_eq_card (Copy.independent r N)]
  exact h

end Eigenforms
end MockCoefficients
