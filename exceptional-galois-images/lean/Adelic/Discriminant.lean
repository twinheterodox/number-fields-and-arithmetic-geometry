module

public import Adelic.Power
public import Mathlib.NumberTheory.NumberField.ExistsRamified
public import Mathlib.NumberTheory.RamificationInertia.Unramified
public import Mathlib.FieldTheory.Galois.Infinite

@[expose] public section
namespace Adelic
open scoped NumberField
open IntermediateField

/-- Normalization of absolute inertia by the orders of its
projections to finite Galois quotients. -/
def InertiaOrders (I : ℕ → Subgroup GQ) : Prop :=
  ∀ (E : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ E] [IsGalois ℚ E],
    letI := NumberField.of_module_finite ℚ E
    ∀ p : ℕ, p.Prime → ∀ P : Ideal (𝓞 E), P.IsPrime → P.LiesOver (Ideal.span {(p:ℤ)}) →
      P.ramificationIdx ℤ = Nat.card ((I p).map (AlgEquiv.restrictNormalHom E))

theorem trivial_of_inertia {I : ℕ → Subgroup GQ} (hi : InertiaOrders I)
    (κ : Type) [CommGroup κ] : UnramifiedTrivial I κ := by
  intro f hf h σ
  let H : ClosedSubgroup GQ := ⟨f.ker,f.ker.isClosed_of_isOpen hf⟩
  let E := fixedField (H : Subgroup GQ)
  have he : E.fixingSubgroup = f.ker := InfiniteGalois.fixingSubgroup_fixedField H
  obtain ⟨hd,hg⟩ := (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois E).mp
    (by rw [he]; exact ⟨hf,inferInstance⟩)
  let _ := NumberField.of_module_finite ℚ E
  have hr : Module.finrank ℚ E = 1 := by
    by_contra hn
    obtain ⟨p,hp,hu⟩ := NumberField.exists_not_isUnramifiedIn (𝒪 := 𝓞 E) hn
    apply hu
    apply Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one.mpr
    intro P hP hl
    rw [hi E p hp P hP hl]
    have hb : (I p).map (AlgEquiv.restrictNormalHom E) = ⊥ := by
      apply bot_unique
      intro y hy
      obtain ⟨g,hg',rfl⟩ := Subgroup.mem_map.mp hy
      rw [Subgroup.mem_bot,← MonoidHom.mem_ker,E.restrictNormalHom_ker,he]
      exact h p hp hg'
    rw [hb,Subgroup.card_bot]
  rw [IntermediateField.finrank_eq_one_iff.mp hr,fixingSubgroup_bot] at he
  rw [← MonoidHom.mem_ker,← he]
  exact Subgroup.mem_top _

end Adelic
