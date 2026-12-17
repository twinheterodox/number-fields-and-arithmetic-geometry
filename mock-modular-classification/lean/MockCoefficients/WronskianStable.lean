module

public import MockCoefficients.WronskianOrbit
public import MockCoefficients.WronskianPower

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Wronskian
open Finset Function
open scoped Classical

open Arcs Jet UpperHalfPlane
open scoped Matrix MatrixGroups Modular ModularForm
variable {J : Type} [Fintype J] {Γ : Subgroup Change} {F : ℍ → ℂ} {k n : ℕ}

theorem lift_independent {f : Fin n → ℂ → ℂ}
    (h : LinearIndependent ℂ (fun i => restrictH (f i))) : Independent upper f := by
  intro c hc
  apply Fintype.linearIndependent_iff.mp h c
  funext z
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
  exact hc z z.im_pos

theorem orbit_matrix (u : Fin n → Change) (f : Fin n → ℂ → ℂ)
    (hf : ∀ i, restrictH (f i) = F ∣[(k:ℤ)] u i)
    (h : ∀ g : Change, F ∣[(k:ℤ)] g ∈
      Submodule.span ℂ (Set.range fun i => F ∣[(k:ℤ)] u i)) (g : Change) :
    ∃ A : Matrix (Fin n) (Fin n) ℂ, ∀ i,
      restrictH (f i) ∣[(k:ℤ)] g = restrictH (combine f A i) := by
  choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun ℂ).mp (h (u i * g))
  refine ⟨Matrix.of fun j i => c i j,fun i => ?_⟩
  rw [hf,← SlashAction.slash_mul,← hc]
  funext z
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,← hf]
  change (∑ j, c i j * f j z) = ∑ j, f j z * c i j
  exact sum_congr rfl fun _ _ => mul_comm ..

theorem power_from_orbit [Γ.FiniteIndex] (hF : F ≠ 0) (b : J → ℍ → ℂ)
    (h : ∀ g ∈ Γ, F ∣[(k:ℤ)] g ∈ Submodule.span ℂ (Set.range b))
    (lift : Change → ℂ → ℂ) (ha : ∀ g, AnalyticOnNhd ℂ (lift g) upper)
    (he : ∀ g, restrictH (lift g) = F ∣[(k:ℤ)] g) :
    ∃ (n : ℕ) (u : Fin n → Change), n ≤ Γ.index * Fintype.card J ∧ 1 ∈ Set.range u ∧
      restrictH (determinant (lift ∘ u)) ≠ 0 ∧
      ∀ g : Change, (restrictH (determinant (lift ∘ u))^12) ∣[(12:ℤ)*(degree n k : ℤ)] g =
        restrictH (determinant (lift ∘ u))^12 := by
  obtain ⟨n,u,hn,hu,hi,hs⟩ := orbit_basis hF b h
  have hi' : Independent upper (lift ∘ u) := by
    apply lift_independent
    simpa only [Function.comp_apply,he] using hi
  have ha' : ∀ i, AnalyticOnNhd ℂ ((lift ∘ u) i) upper := fun i => ha (u i)
  exact ⟨n,u,hn,hu,determinant_ne ha' hi',
    full_level ha' hi' k (orbit_matrix u _ (fun i => he (u i)) hs)⟩

end Wronskian
end MockCoefficients
