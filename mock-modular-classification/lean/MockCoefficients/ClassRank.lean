module

public import MockCoefficients.GroupExpansion

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Arithmetic

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MixedTate
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve
open UpperHalfPlane ModularForm CongruenceSubgroup MatrixGroups LaurentSeries
open scoped Classical ModularForm Modular Manifold
open Arcs
variable {N : ℕ} [NeZero N] {k : ℤ} {f g : ℍ → ℂ}


open Jet Coordinates IntermediateField
variable {r d : ℕ} {ι J : Type} [Fintype ι] [Fintype J] (D : PlaneData ι N r)
  {F G : ℂ → ℂ} {K : IntermediateField ℚ ℂ}

omit [NeZero N] in
theorem polar_eq_algs (hm : Maass N r F G) :
    polarField (-(r:ℤ)) (restrictH F) = algs ↔ Polar algs (-(r:ℤ)) (restrictH F) := by
  constructor
  · intro he
    have hp := polar_over_field hm
    rwa [he] at hp
  · exact fun hp => le_antisymm (polar_le le_rfl hp) (le_polar _ _)

omit [Fintype ι] [Fintype J] [NeZero N] in
theorem PlaneData.empty_iff (g : CuspSpace N r) (L : ι → Option J) :
    IsEmpty (D.Used g L) ↔ ∀ i, D.inShadow g i → L i = none := by
  constructor
  · intro h i hi
    cases he : L i with
    | none => rfl
    | some j => exact (h.false ⟨j,i,he,hi⟩).elim
  · intro h
    refine ⟨fun j => ?_⟩
    obtain ⟨i,hj,hi⟩ := j.property
    rw [h i hi] at hj
    contradiction

/-- Field recovery, classification, support and rank for the actual
harmonic Maass coefficients from the level-wide period statements. -/
theorem PlaneData.rank (hm : Maass N r F G)
    (hi : ∀ γ ∈ Gamma1 N, restrictH F ∣[-(r:ℤ)] γ = restrictH F)
    (c : CuspData 1 d F G) (g : CuspSpace N r) (hg : restrictH G = (g : ℍ → ℂ))
    {L : ι → Option J} {x : J → ℂ} (hx : D.Affine L x) (hk : algs ≤ K)
    (hind : AlgebraicIndependent K x) :
    let a := sequence 1 d r F G
    let E := polarField (-(r:ℤ)) (restrictH F)
    let y := fun j : D.Used g L => x j.val
    let count := (Fintype.card (D.Used g L) : Cardinal)
    generated algs a = generated E y ∧ AlgebraicIndependent K y ∧
    ((∀ n, a n ∈ algs) ↔ Polar algs (-(r:ℤ)) (restrictH F) ∧
       ∀ i, D.inShadow g i → L i = none) ∧
    ∃ (b : ℕ → ℂ) (B : D.Used g L → CuspSpace N r),
      LinearIndependent ℂ B ∧
      (∀ j i, D.u.repr (B j) i ≠ 0 ↔ L i = some j.val ∧ D.inShadow g i) ∧
      MockCoefficients.expansion E a b (MockCoefficients.weight r) (fun n j => cuspRows N r (B j) n) y ∧
      (E = algs →
        Algebra.trdeg algs (adjoin algs (Set.range a)) = count ∧
        Algebra.trdeg K (adjoin K (Set.range a)) = count ∧
        ∀ n, a n ∈ algs ↔ ∀ j, cuspRows N r (B j) n = 0) := by
  intro a E y count
  obtain ⟨b,B,hs,hB,h⟩ := D.grouped_expansion hm hi c g hg hx
  have hy : AlgebraicIndependent K y := hind.comp Subtype.val Subtype.val_injective
  have ht := restrict_independence hk hy
  have ha : E ≤ generated algs a :=
    field_le_coefficients (w := 1) hm (by simpa using c)
  have he := coefficient_field (le_polar _ _) ha (finite_inverse _ _ h.2.2.2.1 hB) h
  refine ⟨he,hy,?_,b,B,?_,hs,h,?_⟩
  · rw [← D.empty_iff,← polar_eq_algs hm]
    exact classify (le_polar _ _) ha (finite_inverse _ _ h.2.2.2.1 hB) h
      fun j hj => outside ht j ((show algs ≤ algs ⊔ adjoin ℚ (y '' {j}ᶜ) from le_sup_left) hj)
  · exact LinearIndependent.of_comp (cuspRows N r) hB
  · intro hE
    change generated algs a = generated E y at he
    change MockCoefficients.expansion E a b _ _ y at h
    rw [hE] at he h
    exact ⟨degree_transfer he ht,degree_transfer (gen_extend hk he) hy,coefficient_test h (outside ht)⟩

end Arithmetic
end MockCoefficients
