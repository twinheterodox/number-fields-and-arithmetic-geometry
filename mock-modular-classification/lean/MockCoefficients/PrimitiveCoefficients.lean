module

public import MockCoefficients.TensorObstruction
public import MockCoefficients.FirstPrimitive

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

open Jet Coordinates Filter
variable {M r w d : ℕ} {F G : ℂ → ℂ}

def integralNeg (w d : ℕ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n ≤ d then (w:ℂ) / (-(n:ℂ)) * a (d-n) else 0

def integralPos (w d : ℕ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  (w:ℂ) / n * a (n+d)

theorem clear_first {X D : ℕ} (hw : 0 < w)
    (h : Denom.ClearsFull (negativePrimitive w d r F G)
      (Denom.jet r w (positivePart w d r F G)) X D) :
    Denom.ClearsFull (integralNeg w d (multiplied w d r F G))
      (integralPos w d (multiplied w d r F G)) X D := by
  have hw' : (w:ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  refine ⟨⟨h.1.1,?_⟩,?_⟩
  · intro n hn
    have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (show 0 < n from (Finset.mem_Icc.mp hn).1)
    rw [integralPos,positive_factor,← mul_assoc (w / (n:ℂ) : ℂ),div_mul_div_cancel₀ hn',
      div_self hw',one_mul]
    exact h.1.2 _ hn
  · intro n hn
    have hn' : -(n:ℂ) ≠ 0 := neg_ne_zero.mpr (by exact_mod_cast hn.ne')
    rw [integralNeg]
    split
    · rw [negative_factor n ‹_›,← mul_assoc (w / -(n:ℂ) : ℂ),div_mul_div_cancel₀ hn',
        div_self hw',one_mul]
      exact h.2 n hn
    · rw [mul_zero]
      exact isIntegral_zero

/-- Small common denominators along a subsequence, with the poles included. -/
def smallIntegral (w d : ℕ) (a : ℕ → ℂ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ᶠ X : ℕ in atTop, ∃ D,
    Denom.ClearsFull (integralNeg w d a) (integralPos w d a) X D ∧ Real.log D < δ * X

theorem large_integral {a : ℕ → ℂ} (hn : ¬ smallIntegral w d a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ X : ℕ in atTop, ∀ D,
      Denom.ClearsFull (integralNeg w d a) (integralPos w d a) X D → δ * X ≤ Real.log D := by
  unfold smallIntegral at hn
  obtain ⟨δ,hδ,he⟩ := not_forall.mp hn |>.imp (fun _ => not_imp.mp)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [not_frequently.mp he] with X hX D hd
  exact le_of_not_gt fun h => hX ⟨D,hd,h⟩

end Arithmetic
end MockCoefficients
