module

public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section
noncomputable section

namespace PrimeBands
open Real Finset

/-- The tolerance for a frequency is proportional to its ordinate.
The integer witness records the number of complete turns. -/
def NearTurn (T γ : ℝ) (q : ℕ) : Prop :=
  ∃ k : ℤ, |γ*q-k*(2*π)| ≤ 2*π*γ/T

private def cell (T γ : ℝ) (ht : 0 < T) (hg : 0 < γ) (n : ℕ) :
    Fin ⌈T/γ⌉₊ :=
  let u := Int.fract (γ*n/(2*π))
  ⟨⌊u * (T/γ)⌋₊, Nat.lt_ceil.mpr ((Nat.floor_le
    (mul_nonneg (Int.fract_nonneg _) (by positivity : 0 ≤ T/γ))).trans_lt
      (mul_lt_of_lt_one_left (div_pos ht hg) (Int.fract_lt_one _)))⟩

private theorem cell_difference {T γ : ℝ} (ht : 0 < T) (hg : 0 < γ) {n m : ℕ}
    (hm : m ≤ n) (h : cell T γ ht hg n = cell T γ ht hg m) :
    NearTurn T γ (n-m) := by
  let x := γ*n/(2*π)
  let y := γ*m/(2*π)
  have h1 : ⌊Int.fract x * (T/γ)⌋₊ = ⌊Int.fract y * (T/γ)⌋₊ :=
    congrArg Fin.val h
  have h2 := Nat.lt_floor_add_one (Int.fract x * (T/γ))
  have h3 := Nat.floor_le (mul_nonneg (Int.fract_nonneg x) (div_pos ht hg).le)
  rw [h1] at h2 h3
  have h4 := Nat.lt_floor_add_one (Int.fract y * (T/γ))
  have h5 := Nat.floor_le (mul_nonneg (Int.fract_nonneg y) (div_pos ht hg).le)
  have bound : |Int.fract x-Int.fract y| ≤ γ/T := by
    apply (mul_le_mul_iff_left₀ (div_pos ht hg)).mp
    rw [show γ/T*(T/γ) = 1 by field_simp, ← abs_of_pos (div_pos ht hg), ← abs_mul, sub_mul, abs_le]
    constructor <;> linarith
  refine ⟨⌊x⌋ - ⌊y⌋, ?_⟩
  rw [Nat.cast_sub hm, Int.cast_sub, ← Int.self_sub_fract, ← Int.self_sub_fract,
    show γ * ((n:ℝ)-m) - (x - Int.fract x - (y - Int.fract y)) * (2*π) =
      (Int.fract x - Int.fract y) * (2*π) by unfold x y; field_simp; ring,
    abs_mul, abs_of_pos (by positivity : 0 < 2*π)]
  exact (mul_le_mul_of_nonneg_right bound (by positivity : 0 ≤ 2*π)).trans
    (le_of_eq (by ring))

/-- A grid of step d provides separation during the pigeonhole argument.
Removing the first S differences on the grid costs at most S centers. -/
private theorem grid {β : Type} [Fintype β] (code : ℕ → β)
    (d S N m : ℕ) (hd : 0 < d) (hs : 0 < S)
    (h : Fintype.card β * (m+S) ≤ N) :
    ∃ Q : Finset ℕ, m ≤ Q.card ∧
      (∀ q ∈ Q, d*S ≤ q ∧ q < d*N ∧ ∃ a b, b ≤ a ∧ q = a-b ∧ code a = code b) ∧
      (∀ q ∈ Q, ∀ z ∈ Q, q < z → q+d ≤ z) := by
  classical
  let f := fun n => code (d*n)
  have hf : ∀ n ∈ range N, f n ∈ (univ : Finset β) := fun _ _ => mem_univ _
  obtain ⟨v,_,hsize⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (n := m+S) hf ⟨f 0,mem_univ _⟩ (by simpa using h)
  let H := (range N).filter fun n => f n = v
  change m+S ≤ H.card at hsize
  have hn : H.Nonempty := card_pos.mp (by omega)
  let b := H.min' hn
  have hb : b ∈ H := H.min'_mem _
  let R := H \ Ico b (b+S)
  have spec (i : ℕ) (hi : i ∈ R) : b+S ≤ i ∧ i < N ∧ f i = v := by
    obtain ⟨hh,ho⟩ := mem_sdiff.mp hi
    have hmin : b ≤ i := H.min'_le _ hh
    have hz := mem_filter.mp hh
    exact ⟨le_of_not_gt fun ht => ho (mem_Ico.mpr ⟨hmin,ht⟩),mem_range.mp hz.1,hz.2⟩
  let g := fun i => d * (i-b)
  refine ⟨R.image g, ?_, ?_, ?_⟩
  · have hcard := card_sdiff_add_card_inter H (Ico b (b+S))
    have hi := card_le_card (inter_subset_right (s₁ := H) (s₂ := Ico b (b+S)))
    rw [Nat.card_Ico] at hi
    rw [card_image_of_injOn]
    · unfold R; omega
    · intro i hi j hj he
      have hi' := (spec i hi).1
      have hj' := (spec j hj).1
      have he' : i-b = j-b := Nat.eq_of_mul_eq_mul_left hd he
      omega
  · intro q hq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    obtain ⟨hlo,hup,he⟩ := spec i hi
    exact ⟨Nat.mul_le_mul_left d (by omega), Nat.mul_lt_mul_of_pos_left (by omega) hd,
      d*i,d*b,Nat.mul_le_mul_left d (by omega),Nat.mul_sub d i b,
      he.trans (mem_filter.mp hb).2.symm⟩
  · intro q hq z hz hqz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hq
    obtain ⟨j,_,rfl⟩ := mem_image.mp hz
    have hl : i-b < j-b := lt_of_not_ge fun hn => hqz.not_ge (Nat.mul_le_mul_left d hn)
    exact (Nat.mul_succ d (i-b)) ▸ Nat.mul_le_mul_left d hl

/-- Simultaneous phase returns for a family with multiplicities, without
a linear independence hypothesis or a minimum spacing between ordinates. -/
theorem phase_centers {ι : Type} [Fintype ι] (γ : ι → ℝ) {T : ℝ}
    (ht : 0 < T) (hg : ∀ i, 0 < γ i)
    (d S N m : ℕ) (hd : 0 < d) (hs : 0 < S)
    (h : (∏ i, ⌈T / γ i⌉₊) * (m+S) ≤ N) :
    ∃ Q : Finset ℕ, m ≤ Q.card ∧
      (∀ q ∈ Q, d*S ≤ q ∧ q < d*N ∧ ∀ i, NearTurn T (γ i) q) ∧
      (∀ q ∈ Q, ∀ z ∈ Q, q < z → q+d ≤ z) := by
  classical
  let code := fun (n : ℕ) i => cell T (γ i) ht (hg i) n
  obtain ⟨Q,hm,hQ,hsep⟩ := grid code d S N m hd hs (by simpa [Fintype.card_pi] using h)
  refine ⟨Q,hm,?_,hsep⟩
  intro q hq
  obtain ⟨hlo,hup,a,b,hle,rfl,he⟩ := hQ q hq
  exact ⟨hlo,hup,fun i => cell_difference ht (hg i) hle (congrFun he i)⟩

end PrimeBands
