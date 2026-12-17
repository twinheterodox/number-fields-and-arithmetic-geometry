module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

@[expose] public section
noncomputable section
namespace MockCoefficients
open IntermediateField Finset
open scoped Classical

def generated {ι : Type} (K : IntermediateField ℚ ℂ) (x : ι → ℂ) :=
  K ⊔ IntermediateField.adjoin ℚ (Set.range x)

/-- A left inverse supported on a finite list of positive coefficient rows.
Index n represents the coefficient at n+1. -/
def separates {ι : Type} (E : IntermediateField ℚ ℂ) (B : ℕ → ι → ℂ) :=
  ∃ (S : Finset ℕ) (W : ι → ℕ → ℂ), (∀ i n, W i n ∈ E) ∧
    ∀ i j, (∑ n ∈ S, W i n * B n j) = if i=j then 1 else 0

def expansion {ι : Type} [Fintype ι] (E : IntermediateField ℚ ℂ)
    (a b w : ℕ → ℂ) (B : ℕ → ι → ℂ) (t : ι → ℂ) :=
  (∀ n, b n ∈ E) ∧ (∀ n, w n ∈ E) ∧ (∀ n, w n ≠ 0) ∧
  (∀ n j, B n j ∈ E) ∧ ∀ n, w n * a n = b n + ∑ j, B n j * t j

-- proofs
private theorem gen_mem {ι : Type} (K : IntermediateField ℚ ℂ) (x : ι → ℂ) (i : ι) :
    x i ∈ generated K x :=
  (show IntermediateField.adjoin ℚ (Set.range x) ≤ generated K x from le_sup_right)
    (subset_adjoin ℚ _ (Set.mem_range_self i))

private theorem gen_le {ι : Type} {K L : IntermediateField ℚ ℂ} {x : ι → ℂ}
    (h : K ≤ L) (hx : ∀ i, x i ∈ L) : generated K x ≤ L :=
  sup_le h (adjoin_le_iff.mpr (by rintro _ ⟨i,rfl⟩; exact hx i))

theorem extraction {ι : Type} [Fintype ι] (S : Finset ℕ) (W : ι → ℕ → ℂ)
    (B : ℕ → ι → ℂ) (h : ∀ i j, (∑ n ∈ S, W i n * B n j) = if i=j then 1 else 0)
    (t : ι → ℂ) (i : ι) :
    (∑ n ∈ S, W i n * (∑ j, B n j*t j)) = t i := by
  simp only [mul_sum,← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul,h]
  simp

/-- Field equality without an independence assumption over the polar field. -/
theorem coefficient_field {ι : Type} [Fintype ι] {K E : IntermediateField ℚ ℂ}
    {a b w : ℕ → ℂ} {B : ℕ → ι → ℂ} {t : ι → ℂ}
    (base : K ≤ E) (polar : E ≤ generated K a) (rank : separates E B)
    (h : expansion E a b w B t) :
    generated K a = generated E t := by
  obtain ⟨hb,hw,hn,hB,eq⟩ := h
  obtain ⟨S,W,hW,inv⟩ := rank
  have le : E ≤ generated E t := le_sup_left
  apply le_antisymm
  · apply gen_le (base.trans le)
    intro n
    rw [← mul_div_cancel_left₀ (a n) (hn n),eq]
    exact (generated E t).div_mem ((generated E t).add_mem (le (hb n))
      ((generated E t).sum_mem fun j _ =>
        (generated E t).mul_mem (le (hB n j)) (gen_mem E t j))) (le (hw n))
  · apply gen_le polar
    intro i
    rw [← extraction S W B inv t i]
    apply (generated K a).sum_mem
    intro n _
    apply (generated K a).mul_mem (polar (hW i n))
    rw [eq_sub_of_add_eq' (eq n).symm]
    exact (generated K a).sub_mem
      ((generated K a).mul_mem (polar (hw n)) (gen_mem K a n)) (polar (hb n))

theorem classify {ι : Type} [Fintype ι] {K E : IntermediateField ℚ ℂ}
    {a b w : ℕ → ℂ} {B : ℕ → ι → ℂ} {t : ι → ℂ}
    (base : K ≤ E) (polar : E ≤ generated K a) (rank : separates E B)
    (h : expansion E a b w B t) (trans : ∀ i, t i ∉ K) :
    (∀ n, a n ∈ K) ↔ E = K ∧ IsEmpty ι := by
  have he := coefficient_field base polar rank h
  constructor
  · intro ha
    have le : generated K a ≤ K := gen_le le_rfl ha
    refine ⟨le_antisymm (polar.trans le) base,⟨fun i => trans i (le ?_)⟩⟩
    rw [he]
    exact gen_mem E t i
  · rintro ⟨rfl,hi⟩
    intro n
    have le : generated E t ≤ E := gen_le le_rfl fun i => isEmptyElim i
    rw [← he] at le
    exact le (gen_mem E a n)

theorem coefficient_test {ι : Type} [Fintype ι] {K : IntermediateField ℚ ℂ}
    {a b w : ℕ → ℂ} {B : ℕ → ι → ℂ} {t : ι → ℂ}
    (h : expansion K a b w B t)
    (ind : ∀ i, t i ∉ K ⊔ IntermediateField.adjoin ℚ (t '' {i}ᶜ))
    (n : ℕ) : a n ∈ K ↔ ∀ i, B n i = 0 := by
  obtain ⟨hb,hw,hn,hB,eq⟩ := h
  constructor
  · intro ha i
    by_contra hne
    let L := K ⊔ IntermediateField.adjoin ℚ (t '' {i}ᶜ)
    have kle : K ≤ L := le_sup_left
    have aux : (∑ j ∈ univ.erase i, B n j * t j) ∈ L := by
      apply L.sum_mem
      intro j hj
      apply L.mul_mem (kle (hB n j))
      apply (show IntermediateField.adjoin ℚ (t '' {i}ᶜ) ≤ L from le_sup_right)
      exact subset_adjoin ℚ _ ⟨j,(mem_erase.mp hj).1,rfl⟩
    have s := eq n
    rw [← add_sum_erase _ _ (mem_univ i)] at s
    apply ind i
    have hm : B n i*t i ∈ L := by
      have mem := L.sub_mem (L.sub_mem (kle (K.mul_mem (hw n) ha)) (kle (hb n))) aux
      rw [s,add_sub_cancel_left,add_sub_cancel_right] at mem
      exact mem
    rw [← mul_div_cancel_left₀ (t i) hne]
    exact L.div_mem hm (kle (hB n i))
  · intro hz
    rw [← mul_div_cancel_left₀ (a n) (hn n),eq]
    simpa [hz] using K.div_mem (hb n) (hw n)

end MockCoefficients
