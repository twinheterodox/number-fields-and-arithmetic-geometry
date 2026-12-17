module

public import MockCoefficients.NewCoordinates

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

open Coordinates Filter
variable {M : ℕ} [NeZero M] {a : ℚ}

omit [NeZero N] in
theorem expansion_wider (hf : Expands N f) (M : ℕ) [NeZero M] :
    HasExpansion (N*M) f (LaurentSeries.expand ⟨M,NeZero.pos M⟩ (Elliptic.MCurve.expansion N f)) :=
  hf.has.expand ⟨M,NeZero.pos M⟩

theorem width_change (hf : Expands N f) (hg : Expands M f) (n : ℤ) :
    rows N f n = rows (N*M) f (M*n) ∧ rows M f n = rows (N*M) f (N*n) := by
  constructor
  · rw [rows,rows,(expansion_wider hf M).eq]
    exact (coeff_expand_mul ⟨M,NeZero.pos M⟩ _ _).symm
  rw [mul_comm N M,rows,rows,(expansion_wider hg N).eq]
  exact (coeff_expand_mul ⟨N,NeZero.pos N⟩ _ _).symm

theorem width_zero (hf : Expands N f) (hg : Expands M f) :
    rows N f 0 = rows M f 0 := by
  obtain ⟨h₁,h₂⟩ := width_change hf hg 0
  rw [mul_zero] at h₁ h₂
  exact h₁.trans h₂.symm

theorem move_numerator_pos (ha : 0 < a) : 0 < a.num.toNat := by
  have := Rat.num_pos.mpr ha
  omega

theorem move_expansion (hf : Expands N f) (ha : 0 < a) (b : ℚ) :
    HasExpansion (N*a.den) (f ∘ move ha b)
      (LaurentSeries.expand ⟨a.num.toNat,move_numerator_pos ha⟩
        (LaurentSeries.rescale (Units.mk0 (rot (b/N)) (regular _)) (Elliptic.MCurve.expansion N f))) := by
  filter_upwards [(move_tendsto ha b).eventually hf.has] with z hz
  erw [hasSumAt_expand,hasSumAt_rescale]
  have he : q N (move ha b z) = rot (b/N) * q (N*a.den) z ^ a.num.toNat := by
    simp only [q,Nat.cast_mul]
    exact change_q (NeZero.pos N) ha b z
  rw [he] at hz
  exact hz

theorem move_zero (hf : Expands N f) (ha : 0 < a) (b : ℚ) {c : ℂ}
    (h0 : rows N f 0 = 0) (hg : Expands M (c • (f ∘ move ha b))) :
    rows M (c • (f ∘ move ha b)) 0 = 0 := by
  have : NeZero a.den := ⟨a.den_ne_zero⟩
  have he := (move_expansion hf ha b).smul c
  rw [width_zero hg he.expands,rows,he.eq,HahnSeries.coeff_smul]
  erw [coeff_expand]
  simp [coeff_rescale,show (Elliptic.MCurve.expansion N f).coeff 0 = 0 from h0]

theorem width_algebraic (hf : Expands N f) (hg : Expands M f)
    (ha : ∀ i, rows N f i ∈ algs) (n : ℤ) : rows M f n ∈ algs := by
  rw [(width_change hf hg n).2,rows,(expansion_wider hf M).eq]
  erw [coeff_expand]
  split
  · exact ha _
  exact zero_mem _

theorem move_algebraic (hf : Expands N f) (ha : 0 < a) (b : ℚ)
    (hu : ∀ i, rows N f i ∈ algs) (hg : Expands M (f ∘ move ha b)) (n : ℤ) :
    rows M (f ∘ move ha b) n ∈ algs := by
  have : NeZero a.den := ⟨a.den_ne_zero⟩
  have he := move_expansion hf ha b
  refine width_algebraic he.expands hg (fun j => ?_) n
  rw [rows,he.eq]
  erw [coeff_expand]
  split
  · erw [coeff_rescale,Units.val_zpow_eq_zpow_val]
    exact mul_mem (algs.toSubfield.zpow_mem (mem_algebraicClosure_iff.mpr (algebraic_rot _)) _) (hu _)
  exact zero_mem _
end Arithmetic
end MockCoefficients
