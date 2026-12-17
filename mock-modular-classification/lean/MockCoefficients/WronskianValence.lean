module

public import MockCoefficients.WronskianStable
public import MockCoefficients.FourierAt
public import Mathlib.NumberTheory.ModularForms.Discriminant

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Wronskian
open Finset Function
open scoped Classical

open Arcs Jet Matrix UpperHalfPlane ModularForm
open scoped Matrix MatrixGroups Modular ModularForm Manifold
variable {k : ℤ} {F : ℍ → ℂ}

theorem negative_full (hk : k < 0) (hf : MDiff F)
    (hi : ∀ g : Change, F ∣[k] g = F) (hb : IsBoundedAtImInfty F) :
    F = 0 := by
  let f : ModularForm 𝒮ℒ k := {
    toFun := F
    slash_action_eq' := by
      rintro _ ⟨g,rfl⟩
      exact hi g
    holo' := hf
    bdd_at_cusps' := by
      intro c hc
      rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
      rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
      intro g _
      rwa [hi] }
  exact ModularFormClass.levelOne_neg_weight_eq_zero hk f

theorem valence (k : ℕ) (hf : MDiff F) (hne : F ≠ 0)
    (hi : ∀ g : Change, (F^12) ∣[(12:ℤ)*(k:ℤ)] g = F^12) :
    ¬ IsBoundedAtImInfty (F^12 / discriminant^(k+1)) := by
  intro hb
  have hd : MDiff discriminant := CuspForm.discriminant.holo'
  have hd' (g : Change) : discriminant ∣[(12:ℤ)] g = discriminant :=
    SlashInvariantForm.slash_action_generators_SL2Z discriminant_S_invariant
      discriminant_T_invariant g
  have ha : MDiff (F^12 / discriminant^(k+1)) :=
    (hf.pow 12).div (hd.pow _) (fun z => pow_ne_zero _ (discriminant_ne_zero z))
  have he : F^12 / discriminant^(k+1) = 0 := by
    refine negative_full (k := 12*(k:ℤ)-((k+1:ℕ):ℤ)*12) (by omega) ha ?_ hb
    intro g
    rw [div_slash_SL2,hi,pow_slash_SL2,hd']
  apply hne
  funext z
  have hz := congrFun he z
  simp only [Pi.div_apply,Pi.pow_apply,Pi.zero_apply] at hz
  exact eq_zero_of_pow_eq_zero (div_eq_zero_iff.mp hz |>.resolve_right
    (pow_ne_zero _ (discriminant_ne_zero z)))

theorem diff_product {I : Type} (s : Finset I) (a : I → ℂ → ℂ) (z : ℂ)
    (h : ∀ i, DifferentiableAt ℂ (a i) z) :
    DifferentiableAt ℂ (fun x => ∏ i ∈ s, a i x) z := by
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h i).mul ih

theorem determinant_holo {n : ℕ} {f : Fin n → ℂ → ℂ}
    (hf : ∀ i, AnalyticOnNhd ℂ (f i) upper) :
    MDiff (restrictH (determinant f)) := by
  apply restrict_holo
  intro z hz
  change DifferentiableAt ℂ (fun x => (jets f x).det) z
  simp only [det_apply,jets,of_apply,Units.smul_def,zsmul_eq_mul]
  refine DifferentiableAt.fun_sum fun p _ => DifferentiableAt.const_mul ?_ _
  exact diff_product univ (fun i => iteratedDeriv (p i).val (f i)) z
    fun i => (analytic_derivatives (hf i z hz) _).differentiableAt

theorem orbit_valence {J : Type} [Fintype J] {Γ : Subgroup Change} [Γ.FiniteIndex]
    {m : ℕ} (hF : F ≠ 0) (b : J → ℍ → ℂ)
    (h : ∀ g ∈ Γ, F ∣[(m:ℤ)] g ∈ Submodule.span ℂ (Set.range b))
    (lift : Change → ℂ → ℂ) (ha : ∀ g, AnalyticOnNhd ℂ (lift g) upper)
    (he : ∀ g, restrictH (lift g) = F ∣[(m:ℤ)] g) :
    ∃ (n : ℕ) (u : Fin n → Change), n ≤ Γ.index * Fintype.card J ∧ 1 ∈ Set.range u ∧
      ¬ IsBoundedAtImInfty (restrictH (determinant (lift ∘ u))^12 /
        discriminant^(degree n m+1)) := by
  obtain ⟨n,u,hn,hu,hne,hi⟩ := power_from_orbit hF b h lift ha he
  exact ⟨n,u,hn,hu,valence _ (determinant_holo (fun i => ha (u i))) hne hi⟩

end Wronskian
end MockCoefficients
