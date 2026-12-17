module

public import MockCoefficients.WronskianBasis
public import MockCoefficients.ModularBol

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Wronskian
open Finset Function
open scoped Classical

open Arcs Jet UpperHalfPlane
open scoped Matrix MatrixGroups Modular ModularForm
variable {J : Type} [Fintype J] {Γ : Subgroup Change} {F : ℍ → ℂ} {k : ℤ}

def orbitRows (Γ : Subgroup Change) (k : ℤ) (b : J → ℍ → ℂ)
    (p : (Change ⧸ Γ) × J) := b p.2 ∣[k] p.1.out⁻¹

theorem extend_span (b : J → ℍ → ℂ)
    (h : ∀ g ∈ Γ, F ∣[k] g ∈ Submodule.span ℂ (Set.range b)) (g : Change) :
    F ∣[k] g ∈ Submodule.span ℂ (Set.range (orbitRows Γ k b)) := by
  let x : Change ⧸ Γ := QuotientGroup.mk g⁻¹
  have ht : (g⁻¹)⁻¹ * x.out ∈ Γ := QuotientGroup.eq.mp (QuotientGroup.out_eq' x).symm
  rw [inv_inv] at ht
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (h _ ht)
  rw [show g = (g*x.out)*x.out⁻¹ by group,SlashAction.slash_mul,← hc]
  simp only [SlashAction.sum_slash,ModularForm.SL_smul_slash]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨(x,j),rfl⟩)

theorem orbit_basis [Γ.FiniteIndex] (hF : F ≠ 0) (b : J → ℍ → ℂ)
    (h : ∀ g ∈ Γ, F ∣[k] g ∈ Submodule.span ℂ (Set.range b)) :
    ∃ (n : ℕ) (u : Fin n → Change), n ≤ Γ.index * Fintype.card J ∧ 1 ∈ Set.range u ∧
      LinearIndependent ℂ (fun i => F ∣[k] u i) ∧
      ∀ g : Change, F ∣[k] g ∈ Submodule.span ℂ (Set.range fun i => F ∣[k] u i) := by
  let : Fintype (Change ⧸ Γ) := Fintype.ofFinite _
  obtain ⟨n,u,hn,hu,hi,he⟩ := select_basis (fun g : Change => F ∣[k] g)
    (orbitRows Γ k b) 1 (by simpa only [SlashAction.slash_one] using hF) (extend_span b h)
  rw [Fintype.card_prod,← Nat.card_eq_fintype_card] at hn
  exact ⟨n,u,hn,hu,hi,he⟩

end Wronskian
end MockCoefficients
