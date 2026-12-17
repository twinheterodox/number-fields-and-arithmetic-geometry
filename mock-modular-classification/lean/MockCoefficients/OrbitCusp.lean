module

public import MockCoefficients.Laurent

@[expose] public section
noncomputable section
namespace MockCoefficients
open Function


namespace Arcs
open Complex Filter MeasureTheory Set
open UpperHalfPlane hiding I
open scoped Matrix Modular MatrixGroups ModularForm Topology Classical

open ModularGroup
variable {H : ℂ → ℂ} {k : ℕ} {Γ : Subgroup Change}

def Invariant (Γ : Subgroup Change) (k : ℕ) (H : ℂ → ℂ) :=
  ∀ g ∈ Γ, (restrictH H) ∣[(k:ℤ)] g = restrictH H

theorem Invariant.translate (h : Invariant Γ k H) (g p : Change) (hp : p ∈ Γ) :
    atCusp k H (g*p) = atCusp k H g := by
  rw [atCusp,atCusp,mul_inv_rev,SlashAction.slash_mul,h _ (Γ.inv_mem hp)]

theorem Invariant.orbit [Γ.FiniteIndex] (h : Invariant Γ k H) :
    (range (atCusp k H)).Finite := by
  refine (finite_range (fun x : Change ⧸ Γ => atCusp k H x.out)).subset ?_
  rintro _ ⟨g,rfl⟩
  let x : Change ⧸ Γ := QuotientGroup.mk g
  have hp : g⁻¹ * x.out ∈ Γ := QuotientGroup.eq.mp (QuotientGroup.out_eq' x).symm
  refine ⟨x,?_⟩
  simpa using h.translate g _ hp

theorem lower_unipotent (Γ : Subgroup Change) [Γ.FiniteIndex] :
    ∃ p ∈ Γ, p 1 0 ≠ 0 := by
  obtain ⟨n,hn,_,h⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (Subgroup.index_ne_zero_of_finite (H := Γ)) (S * T * S⁻¹)
  refine ⟨_,h,?_⟩
  rw [conj_pow,← zpow_natCast,S_inv,Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_mul,coe_T_zpow]
  simp [S,Matrix.mul_apply,Fin.sum_univ_two,hn.ne']

theorem Invariant.representative [Γ.FiniteIndex] (h : Invariant Γ k H) (g : Change) :
    ∃ j : Chart, atCusp k H j.val = atCusp k H g := by
  by_cases e : g 1 0 = 0
  · have hd : g 1 1 ≠ 0 := by
      intro h₀
      have hu := g.det_coe
      rw [Matrix.det_fin_two,e,h₀] at hu
      norm_num at hu
    obtain ⟨p,hp,hn⟩ := lower_unipotent Γ
    refine ⟨⟨g*p,?_⟩,h.translate g p hp⟩
    simp [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two,e,hd,hn]
  exact ⟨⟨g,e⟩,rfl⟩

end Arcs

end MockCoefficients
