module

public import Multiplicity.Norm
public import Multiplicity.Obstruction

@[expose] public section
noncomputable section
namespace Multiplicity
open Finset

variable {k : ℕ} {m : Labels k → ℕ}

variable {o : Ordinary m} {b : Labels k}

theorem Cyclic.three (c : Cyclic o b) : o.mass b ≤ ∑ i, c.lower i := by
  let f : Fin 3 × Fin (o.count b) → Fin c.size := fun p => c.lift p.1 p.2
  have hi : Function.Injective f := by
    rintro ⟨j,t⟩ ⟨l,u⟩ h
    change c.lift j t = c.lift l u at h
    have hj := congrArg c.central h
    rw [c.restriction, c.restriction] at hj
    subst l
    exact Prod.ext rfl (c.pullback j h)
  have hl := sum_le_sum_of_subset_of_nonneg (f := c.lower)
    (subset_univ (univ.image f)) (fun i _ _ => c.nonneg i)
  rw [sum_image hi.injOn, Fintype.sum_prod_type] at hl
  simpa [f, c.jacquet, Ordinary.mass] using hl

theorem Returns.support (r : Returns b) (a) (ha : b ≠ diagonal a) :
    ∑ j, r.value a j = 0 := by
  apply sum_eq_zero
  intro j _
  by_contra h
  exact ha (funext fun i => (r.regular (r.principalSeries a j h i)).symm)

theorem Cyclic.balance (c : Cyclic o b) :
    (∑ i, c.lower i) * c.upper.order = ∑ a, ∑ j, c.upper.value a j := by
  have hp : (0 : ℝ) < c.upper.order := by exact_mod_cast c.upper.pos
  have h := c.stabilization.matching
  norm_num only [Nat.cast_ofNat] at h
  rw [c.other.zero, zero_add, Returns.trace] at h
  field_simp at h
  linarith

theorem Cyclic.cap (c : Cyclic o b) : o.mass b ≤ 1 := by
  refine c.three.trans ?_
  have hp : (0 : ℝ) < c.upper.order := by exact_mod_cast c.upper.pos
  apply le_of_mul_le_mul_right _ hp
  rw [c.balance, one_mul, sum_eq_single (b 0)]
  · simpa using sum_le_card_nsmul univ (c.upper.value (b 0)) 1
      (fun j _ => c.upper.unitary _ j)
  · exact fun a _ ha => c.upper.support a (fun h => ha (congrFun h 0).symm)
  · simp

theorem Cyclic.off (c : Cyclic o b) (h : ∀ a, b ≠ diagonal a) : o.mass b = 0 := by
  have hz := c.balance
  rw [sum_eq_zero (fun a _ => c.upper.support a (h a))] at hz
  have hp : (0 : ℝ) < c.upper.order := by exact_mod_cast c.upper.pos
  exact le_antisymm (c.three.trans (le_of_eq ((mul_eq_zero.mp hz).resolve_right hp.ne')))
    (o.nonneg b)

theorem from_comparisons (c : Comparisons o) (hp : 0 < o.mass (diagonal firstLabel)) :
    law m (m sample) := by
  have empty (b) (h : ¬ 0 < o.count b) : o.mass b = 0 := by
    have : IsEmpty (Fin (o.count b)) := ⟨fun i => by have := i.isLt; omega⟩
    simp [Ordinary.mass]
  refine recover (w := fun a => o.mass (diagonal a)) ?_ (o.reduce ?_) hp
  · intro a _
    refine ⟨o.nonneg _, ?_⟩
    by_cases h : 0 < o.count (diagonal a)
    · exact (c _ (o.split _ h)).cap
    · rw [empty _ h]; norm_num
  · intro b hb
    by_cases h : 0 < o.count b
    · exact (c _ (o.split _ h)).off hb
    · exact empty b h

end Multiplicity
