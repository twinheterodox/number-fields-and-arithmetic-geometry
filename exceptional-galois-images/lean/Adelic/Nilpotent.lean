module

public import Adelic.Propagation
public import Mathlib.GroupTheory.Nilpotent

@[expose] public section
noncomputable section
namespace Adelic
open Subgroup

variable {U : Type} [Group U]

/-- In a nilpotent group, surjectivity modulo commutators suffices,
without any finite generation assumption. -/
theorem lift_nilpotent [Group.IsNilpotent U] (A : Subgroup U)
    (he : A ⊔ commutator U = ⊤) : A = ⊤ := by
  have h : ∀ i, A ⊔ (⊤ : Subgroup U).lowerCentralSeries i = ⊤ := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      let K := (⊤ : Subgroup U).lowerCentralSeries i
      let H := A ⊔ ⁅K,⊤⁆
      have ha : A ≤ H := le_sup_left
      have hk : ⁅K,⊤⁆ ≤ H := le_sup_right
      have hn : H.Normal := by
        apply normalizer_eq_top_iff.mp
        apply top_unique
        rw [← ih]
        exact sup_le (ha.trans H.le_normalizer)
          (le_normalizer_iff_commutator_le_right.mpr
            ((commutator_mono_right le_top).trans hk))
      have ht : H ⊔ K = ⊤ := top_unique (ih.ge.trans (sup_le_sup_right ha K))
      have hc : commutator U ≤ H := by
        change ⁅(⊤ : Subgroup U),⊤⁆ ≤ H
        have h2 : ⁅(⊤ : Subgroup U),(⊤ : Subgroup U)⁆ = ⁅H ⊔ K,(⊤ : Subgroup U)⁆ := by rw [ht]
        rw [h2,commutator_sup_right]
        exact sup_le (commutator_le_left H ⊤) hk
      rw [lowerCentralSeries_succ]
      exact top_unique (he.ge.trans (sup_le ha hc))
  obtain ⟨i,hi⟩ := nilpotent_iff_lowerCentralSeries.mp (inferInstance : Group.IsNilpotent U)
  simpa only [hi,sup_bot_eq] using h i

variable {k : Type} [Field k] {J : Type}

/-- The simple coordinates of a regular unipotent have full torus
orbit on the locus with all coordinates nonzero. -/
theorem coordinate_span [Infinite k] (π : U →* Multiplicative (J → k)) (A : Subgroup U)
    (a : U) (ha : ∀ j, (π a).toAdd j ≠ 0)
    (ht : ∀ t : J → kˣ, ∃ u ∈ A, ∀ j, (π u).toAdd j = t j * (π a).toAdd j) :
    ∀ b : J → k, ∃ u ∈ A, (π u).toAdd = b := by
  classical
  have avoid' : ∀ j : J, ∀ x : k, ∃ y : k, y ≠ 0 ∧ x + y ≠ 0 := by
    intro _ x
    obtain ⟨y,hy⟩ := ((Set.finite_singleton (-x)).insert (0:k)).exists_notMem
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at hy
    exact ⟨y,hy.1,fun h => hy.2 (eq_neg_of_add_eq_zero_right h)⟩
  have all : ∀ b : J → k, (∀ j, b j ≠ 0) → ∃ u ∈ A, (π u).toAdd = b := by
    intro b hb
    obtain ⟨u,hu,he⟩ := ht (fun j => Units.mk0 (b j / (π a).toAdd j) (div_ne_zero (hb j) (ha j)))
    exact ⟨u,hu,funext fun j => (he j).trans (div_mul_cancel₀ _ (ha j))⟩
  intro b
  choose y hy hy' using fun j => avoid' j (b j)
  obtain ⟨u,hu,hu'⟩ := all (b+y) hy'
  obtain ⟨v,hv,hv'⟩ := all y hy
  refine ⟨u*v⁻¹,A.mul_mem hu (A.inv_mem hv),?_⟩
  simp [hu',hv']

theorem coord_full [Group.IsNilpotent U] (π : U →* Multiplicative (J → k)) (A : Subgroup U)
    (hk : π.ker ≤ commutator U) (h : ∀ b : J → k, ∃ u ∈ A, (π u).toAdd = b) : A = ⊤ := by
  apply lift_nilpotent
  apply top_unique
  intro x _
  obtain ⟨u,hu,hx⟩ := h (π x).toAdd
  have he := Multiplicative.toAdd.injective hx
  have hv : u⁻¹*x ∈ π.ker := by rw [MonoidHom.mem_ker,map_mul,map_inv,he,inv_mul_cancel]
  exact mem_sup_of_normal_right.mpr ⟨u,hu,_,hk hv,mul_inv_cancel_left u x⟩

end Adelic
