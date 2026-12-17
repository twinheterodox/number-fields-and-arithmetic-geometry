module

public import MockCoefficients.Pole

@[expose] public section
noncomputable section
namespace MockCoefficients
open Function


namespace Arcs
open Set
open scoped Classical

/-- Rational centers and pole rates. Several charts may describe the same
center. No finiteness assumption on the set of charts is required. -/
structure Charts (J : Type) where
  c : J → ℤ
  d : J → ℤ
  μ : J → ℝ
  nc : ∀ j, c j ≠ 0
  nn : ∀ j, 0 ≤ μ j
  finite : (range μ).Finite
  pole : ∃ j, 0 < μ j

theorem finite_int (B : ℝ) : {z : ℤ | |(z:ℝ)| ≤ B}.Finite := by
  obtain ⟨n,hn⟩ := exists_nat_gt B
  refine (finite_Icc (-(n:ℤ)) (n:ℤ)).subset fun z hz => ?_
  have ht : |(z:ℝ)| ≤ n := le_trans hz hn.le
  exact_mod_cast abs_le.mp ht

theorem greatest {S : Set ℝ} (hs : S.Finite) (hne : S.Nonempty) :
    ∃ x ∈ S, ∀ y ∈ S, y ≤ x := by
  have h : hs.toFinset.Nonempty := by simpa using hne
  exact ⟨_,hs.mem_toFinset.mp (hs.toFinset.max'_mem h),
    fun y hy => hs.toFinset.le_max' y (hs.mem_toFinset.mpr hy)⟩

namespace Charts
variable {J : Type} (D : Charts J)

def center (j : J) : ℝ := -(D.d j : ℝ) / D.c j
def rate (j : J) : ℝ := D.μ j / (D.c j : ℝ)^2

theorem c_ne (j : J) : (D.c j : ℝ) ≠ 0 := by exact_mod_cast D.nc j

theorem rate_nn (j : J) : 0 ≤ D.rate j :=
  div_nonneg (D.nn j) (sq_nonneg _)

theorem c_bound {t : ℝ} (ht : 0 < t) :
    ∃ B : ℝ, ∀ j, t ≤ D.rate j → |(D.c j : ℝ)| ≤ B := by
  obtain ⟨U,hu⟩ := D.finite.bddAbove
  refine ⟨Real.sqrt (U/t),fun j hj => Real.le_sqrt_of_sq_le ?_⟩
  rw [sq_abs,le_div_iff₀ ht,mul_comm]
  exact ((le_div_iff₀ (sq_pos_of_ne_zero (D.c_ne j))).mp hj).trans (hu (mem_range_self _))

theorem high_finite {t : ℝ} (ht : 0 < t) :
    ((range D.rate) ∩ Ici t).Finite := by
  obtain ⟨B,hb⟩ := D.c_bound ht
  refine (D.finite.image2 (fun u (z : ℤ) => u / (z:ℝ)^2) (finite_int B)).subset ?_
  rintro _ ⟨⟨j,rfl⟩,hj⟩
  exact ⟨_,mem_range_self j,_,hb j hj,rfl⟩

/-- The maximum is attained and there is a gap below it. -/
theorem maximum :
    ∃ b δ : ℝ, 0 < b ∧ 0 < δ ∧ δ ≤ b/2 ∧ b ∈ range D.rate ∧
      ∀ j, D.rate j = b ∨ D.rate j ≤ b-δ := by
  obtain ⟨j,hj⟩ := D.pole
  have h : 0 < D.rate j := div_pos hj (sq_pos_of_ne_zero (D.c_ne j))
  obtain ⟨b,hb,hu⟩ := greatest (D.high_finite h) ⟨_,mem_range_self j,le_rfl⟩
  have hb' : 0 < b := h.trans_le hb.2
  have ht := ((D.high_finite (half_pos hb')).inter_of_left (Iio b)).insert (b/2)
  obtain ⟨x,hx,hm⟩ := greatest ht ⟨_,mem_insert _ _⟩
  have hx' : x < b := by
    rcases hx with rfl|hx
    · exact half_lt_self hb'
    exact hx.2
  have hl := hm _ (mem_insert _ _)
  refine ⟨b,b-x,hb',sub_pos.mpr hx',by linarith,hb.1,fun i => ?_⟩
  have hi : D.rate i ≤ b := by
    by_cases e : D.rate j ≤ D.rate i
    · exact hu _ ⟨mem_range_self i,e⟩
    exact (le_of_not_ge e).trans hb.2
  rcases hi.eq_or_lt with e|e
  · exact Or.inl e
  right
  rw [sub_sub_cancel]
  by_cases h' : b/2 ≤ D.rate i
  · exact hm _ (Or.inr ⟨⟨mem_range_self i,h'⟩,e⟩)
  exact (le_of_not_ge h').trans hl

end Charts
end Arcs

end MockCoefficients
