module

public import MockCoefficients.Slopes

@[expose] public section
noncomputable section
namespace MockCoefficients
open Finset Function


open IntermediateField
variable {K E : IntermediateField ℚ ℂ} {ι J : Type} {t : J → ℂ}

theorem restrict_independence (h : K ≤ E) (hi : AlgebraicIndependent E t) :
    AlgebraicIndependent K t := by
  let _ : Algebra K E := (inclusion h).toAlgebra
  have : IsScalarTower K E ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact hi.restrictScalars (algebraMap K E).injective

theorem gen_eq {a : ι → ℂ} : generated K a = K ↔ ∀ i, a i ∈ K := by
  constructor
  · intro h i
    rw [← h]
    exact (show adjoin ℚ (Set.range a) ≤ generated K a from le_sup_right)
      (subset_adjoin ℚ _ (Set.mem_range_self i))
  · intro h
    apply le_antisymm _ le_sup_left
    apply sup_le le_rfl
    apply adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact h i

theorem gen_extend {σ : Type} {a : ι → ℂ} {b : σ → ℂ} (h : K ≤ E)
    (he : generated K a = generated K b) : generated E a = generated E b := by
  have hu (F : IntermediateField ℚ ℂ) : E ⊔ (K ⊔ F) = E ⊔ F := by
    rw [← sup_assoc, sup_eq_left.mpr h]
  unfold generated at *
  rw [← hu (adjoin ℚ (Set.range a)), he, hu]

theorem degree_transfer [Fintype J] {a : ι → ℂ} (he : generated K a = generated K t)
    (hi : AlgebraicIndependent K t) :
    Algebra.trdeg K (adjoin K (Set.range a)) = (Fintype.card J : Cardinal) := by
  have eq : adjoin K (Set.range a) = adjoin K (Set.range t) := by
    apply IntermediateField.restrictScalars_injective ℚ
    rw [restrictScalars_adjoin_eq_sup,restrictScalars_adjoin_eq_sup]
    exact he
  rw [eq]
  exact exact_degree hi


variable {P : Type} [Fintype J] {v : P → ℂ} {a b w : ℕ → ℂ} {B : ℕ → J → ℂ}

/-- Classification and field recovery for the twist-class expansion.
Neither the left inverse nor a parameter separation criterion is required as input. -/
theorem field_and_classification
    (hp : generated K v ≤ generated K a)
    (hb : LinearIndependent ℂ (fun i n => B n i))
    (h : expansion (generated K v) a b w B t)
    (hi : AlgebraicIndependent K t) :
    generated K a = generated (generated K v) t ∧
      ((∀ n, a n ∈ K) ↔ (∀ p, v p ∈ K) ∧ IsEmpty J) := by
  have hsep := finite_inverse _ _ h.2.2.2.1 hb
  refine ⟨coefficient_field le_sup_left hp hsep h, ?_⟩
  rw [← gen_eq (a := v)]
  exact classify le_sup_left hp hsep h fun i ht => outside hi i
    ((show K ≤ K ⊔ adjoin ℚ (t '' {i}ᶜ) from le_sup_left) ht)

/-- Recover both transcendence degrees and the coefficientwise zero criterion
in the algebraic principal part case. E may include pi and holomorphic periods. -/
theorem ranks_and_test (hKE : K ≤ E) (hv : ∀ p, v p ∈ K)
    (hb : LinearIndependent ℂ (fun i n => B n i))
    (h : expansion (generated K v) a b w B t)
    (hi : AlgebraicIndependent E t) :
    Algebra.trdeg K (adjoin K (Set.range a)) = (Fintype.card J : Cardinal) ∧
    Algebra.trdeg E (adjoin E (Set.range a)) = (Fintype.card J : Cardinal) ∧
    ∀ n, a n ∈ K ↔ ∀ i, B n i = 0 := by
  rw [gen_eq.mpr hv] at h
  have hk := restrict_independence hKE hi
  have he := coefficient_field (K := K) le_rfl le_sup_left
    (finite_inverse K B h.2.2.2.1 hb) h
  exact ⟨degree_transfer he hk, degree_transfer (gen_extend hKE he) hi,
    coefficient_test h (outside hk)⟩


omit [Fintype J] in
theorem generated_mono {a : ι → ℂ} (hk : K ≤ E) (ha : ∀ i, a i ∈ E) :
    generated K a ≤ E := by
  apply sup_le hk
  apply adjoin_le_iff.mpr
  rintro _ ⟨i,rfl⟩
  exact ha i

omit [Fintype J] in
theorem member_generated (K : IntermediateField ℚ ℂ) (a : ι → ℂ) (i : ι) :
    a i ∈ generated K a :=
  (show adjoin ℚ (Set.range a) ≤ generated K a from le_sup_right)
    (subset_adjoin ℚ _ (Set.mem_range_self i))

/-- Pooling the families counts each class only once, even when two forms
share the same class or have different sets of active classes. -/
theorem family_rank {I : Type} {U : I → Type} {A : I → ℕ → ℂ}
    (index : ∀ i, U i → J) (cover : ∀ j, ∃ i u, index i u = j)
    (h : ∀ i, generated K (A i) = generated K (t ∘ index i))
    (hKE : K ≤ E) (hi : AlgebraicIndependent E t) :
    Algebra.trdeg E (adjoin E (Set.range (fun x : I × ℕ => A x.1 x.2))) =
      (Fintype.card J : Cardinal) := by
  let a (x : I × ℕ) := A x.1 x.2
  apply degree_transfer _ hi
  apply gen_extend hKE
  apply le_antisymm
  · apply generated_mono le_sup_left
    rintro ⟨i,n⟩
    have hm := member_generated K (A i) n
    rw [h i] at hm
    exact generated_mono (a := t ∘ index i) le_sup_left
      (fun u => member_generated K t (index i u)) hm
  · apply generated_mono le_sup_left
    intro j
    obtain ⟨i,u,rfl⟩ := cover j
    have hm := member_generated K (t ∘ index i) u
    rw [← h i] at hm
    exact generated_mono (a := A i) le_sup_left
      (fun n => member_generated K a (i,n)) hm

end MockCoefficients
