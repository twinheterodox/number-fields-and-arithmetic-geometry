module

public import MockCoefficients.ResidualZero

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
variable {d : ℕ}

def degLinear (r M d : ℕ) (hd : 0 < d) : Forms r M →ₗ[ℂ] (ℍ → ℂ) where
  toFun f := degenerate r d f
  map_add' f g := SlashAction.add_slash _ _ (⇑f) (⇑g)
  map_smul' c f := rat_smul_slash (pos_V hd) _ f c

variable [NeZero N]

theorem residual_lower (hd : M*d ∣ N) [NeZero M] {f : Forms r N} (hf : f ∈ residual r N)
    (i : Copy r M) : pairing (wt r) f (degenerate r d i.liftForm) = 0 := by
  have hd' := Nat.pos_of_mul_pos_left (Nat.pos_of_dvd_of_pos hd (NeZero.pos N))
  let j : Copy r N := ⟨i.f,i.d*d,by rw [← mul_assoc]; exact (mul_dvd_mul_right i.dvd d).trans hd⟩
  have h : pairing (wt r) f j.liftForm = 0 := pairing_symm_zero (hf j)
  rw [j.lift_eq,map_smul,smul_eq_mul] at h
  have hz := (mul_eq_zero.mp h).resolve_left (inv_ne_zero j.factor_ne)
  rw [i.lift_eq,degenerate,degenerate,rat_smul_slash (pos_V hd'),← SlashAction.slash_mul,
    V_mul i.pos hd',map_smul]
  exact (congrArg _ hz).trans (smul_zero _)

theorem spanning (r : ℕ) : ∀ (N : ℕ) [NeZero N],
    Submodule.span ℂ (Set.range (fun i : Copy r N => i.liftForm)) = ⊤ := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro hn
    apply copies_span
    intro f hf
    rw [isNew_iff (of_gamma1 f) (NeZero.pos N)]
    intro M d hm hd g
    have hp := Nat.pos_of_dvd_of_pos hd (NeZero.pos N)
    have : NeZero M := ⟨(Nat.pos_of_mul_pos_right hp).ne'⟩
    let L := (pairing (wt r) f).comp (degLinear r M d (Nat.pos_of_mul_pos_left hp))
    have h : Submodule.span ℂ (Set.range (fun i : Copy r M => i.liftForm)) ≤
        LinearMap.ker L := by
      rw [Submodule.span_le]
      rintro _ ⟨i,rfl⟩
      exact residual_lower hd hf i
    rw [ih M hm] at h
    exact LinearMap.mem_ker.mp (h (by trivial : g ∈ (⊤ : Submodule ℂ _)))

/-- Complete primitive decomposition, including every degeneracy at the level. -/
def newBasis (r N : ℕ) [NeZero N] : Module.Basis (Copy r N) ℂ (Forms r N) :=
  Module.Basis.mk (Copy.independent r N) (spanning r N).ge

theorem newBasis_apply (i : Copy r N) : newBasis r N i = i.liftForm :=
  Module.Basis.mk_apply _ _ _

instance copyFinite (r N : ℕ) [NeZero N] : Finite (Copy r N) :=
  letI : FiniteDimensional ℂ (Forms r N) := Elliptic.finiteDim_CuspForm _ _
  (Copy.independent r N).finite

end Eigenforms
end MockCoefficients
