module

public import MockCoefficients.LowWeight
public import MockCoefficients.Harmonic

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


open Jet Coordinates

variable {M r w d : ℕ} {F G : ℂ → ℂ}

theorem zero_integral (s : ℝ) (r : ℕ) : antiIntegral s r 0 = 0 := by
  have hi : integralCoeff s 0 = 0 := by funext i; simp [integralCoeff]
  have hp : primitive s 0 = 0 := by funext z; simp [primitive,hi]
  induction r with
  | zero => funext z; simp [antiIntegral,factor,hp]
  | succ r ih => funext z; simp [antiIntegral,factor,hp,hi,ih]

theorem zero_plus (hG : restrictH G = 0) (F : ℂ → ℂ) (s : ℝ) (r : ℕ) :
    plus s r F G = F := by
  have hs : shadowCoeff s G = 0 := by funext i; simp [shadowCoeff,hG,qExpansion_zero]
  funext z
  simp [plus,hs,correction,zero_integral]

theorem zero_weak (h : Maass M r F G) (hG : restrictH G = 0) [NeZero M] :
    Weak M (-(r:ℤ)) (restrictH F) := by
  obtain ⟨d,c⟩ := h.at_infinity
  have he := c.expansion h.toWithShadow
  rw [zero_plus hG] at he
  refine ⟨h.invariant,he.holomorphic,fun γ => ?_⟩
  obtain ⟨e,hc⟩ := h.cusp γ
  have hx := CuspData.expansion hc (h.toWithShadow.acted γ)
  have hz : restrictH (cuspShadow γ r G) = 0 := by
    rw [cuspShadow_eq,hG,SlashAction.zero_slash]
  rw [zero_plus hz,acted_eq] at hx
  exact expands_of_clear hx

theorem expand_width (hM : 0 < M) [NeZero w] [NeZero (w*M)]
    (he : Expansion w d f) (i : ℤ) :
    rows (w*M) f (M*i) = rows w f i := by
  have hs := (expands_of_clear he).has.expand ⟨M,hM⟩
  change HasExpansion (w*M) f (LaurentSeries.expand ⟨M,hM⟩ (Elliptic.MCurve.expansion w f)) at hs
  rw [rows,hs.eq]
  exact coeff_expand_mul ⟨M,hM⟩ _ _

theorem zero_coeff_row (h : Maass M r F G) (c : CuspData w d F G)
    (hG : restrictH G = 0) (n : ℕ) :
    positivePart w d r F G n = rows (w*M) (restrictH F) (M*(n:ℤ)) := by
  have hw : 0 < w := by exact_mod_cast c.width
  let : NeZero w := ⟨hw.ne'⟩
  let : NeZero (w*M) := ⟨(mul_pos hw h.level).ne'⟩
  have he := c.expansion h.toWithShadow
  rw [zero_plus hG] at he
  rw [positivePart,Jet.coeff,zero_plus hG,entry_rows he,expand_width h.level he]
  simp

/-- At every integral period, a zero shadow and algebraic polar data imply
algebraicity and a single common denominator for all positive coefficients. -/
theorem zero_shadow_denominator (h : Maass M r F G) (c : CuspData w d F G)
    (hG : restrictH G = 0) (hp : Polar algs (-(r:ℤ)) (restrictH F)) :
    ∃ D : ℕ, 0 < D ∧ ∀ n : ℕ, 0 < n →
      positivePart w d r F G n ∈ algs ∧
      IsIntegral ℤ ((D:ℂ) * positivePart w d r F G n) := by
  have hw : 0 < w := by exact_mod_cast c.width
  have H := raise_level h hw
  let : NeZero (w*M) := ⟨H.level.ne'⟩
  have hf := zero_weak H hG
  obtain ⟨D,hD,hb⟩ := hf.small.algebraic
  refine ⟨D,hD,fun n hn => ?_⟩
  rw [zero_coeff_row h c hG]
  have ha := low_algebraic hf (by simp) hp ((M:ℤ)*n) (by have := h.level; positivity)
  exact ⟨ha,hb _ ha⟩

theorem zero_classification (h : Maass M r F G) (c : CuspData w d F G)
    (hG : restrictH G = 0) :
    (∀ n : ℕ, 0 < n → positivePart w d r F G n ∈ algs) ↔
      Polar algs (-(r:ℤ)) (restrictH F) := by
  refine ⟨period_descent h c le_rfl,fun hp => ?_⟩
  obtain ⟨_,_,hb⟩ := zero_shadow_denominator h c hG hp
  exact fun n hn => (hb n hn).1

end Arithmetic
end MockCoefficients
