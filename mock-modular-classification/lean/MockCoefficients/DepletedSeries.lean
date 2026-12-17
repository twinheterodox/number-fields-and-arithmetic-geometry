module

public import MockCoefficients.DepletedShadow
public import MockCoefficients.IntegralCriterion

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

open Jet Coordinates Projection Filter
variable {M r w d q : ℕ} {F G : ℂ → ℂ}

def deplete (d q : ℕ) (a : ℕ → ℂ) (n : ℕ) := if n ≡ d [MOD q] then 0 else a n

theorem depleted_series (h : WithShadow r F G) (c : CuspData w d F G) (hq : 0 < q) :
    FourierAt w d (bol r (F - project w q 0 F)) (deplete d q (multiplied w d r F G)) := by
  have ht := projected_series h c hq 0
  have hf : FourierAt w d (bol r F) (multiplied w d r F G) := by
    unfold multiplied
    simpa only [Complex.ofReal_natCast] using c.bol_series h
  refine ⟨c.width,fun u hu => ?_⟩
  rw [bol,iter_sub (h.smooth _ hu) ((h.projected w q 0).smooth _ hu),sub_div,mul_sub]
  refine ((hf.sum u hu).sub (ht.sum u hu)).congr_fun fun n => ?_
  simp only [deplete,zero_add,multiplied]
  split <;> simp

theorem clear_depleted {a : ℕ → ℂ} {X D : ℕ}
    (h : Denom.ClearsFull (integralNeg w d a) (integralPos w d a) X D) (q : ℕ) :
    Denom.ClearsFull (integralNeg w d (deplete d q a))
      (integralPos w d (deplete d q a)) X D := by
  refine ⟨⟨h.1.1,fun n hn => ?_⟩,fun n hn => ?_⟩
  · unfold integralPos deplete
    split
    · simpa only [mul_zero] using (isIntegral_zero : IsIntegral ℤ (0:ℂ))
    · exact h.1.2 n hn
  · have hh := h.2 n hn
    unfold integralNeg at *
    unfold deplete
    split_ifs at * <;> first | exact hh | simpa only [mul_zero] using (isIntegral_zero : IsIntegral ℤ (0:ℂ))

theorem smallIntegral.deplete_all {a : ℕ → ℂ} (h : smallIntegral w d a)
    (q : ℕ) : smallIntegral w d (deplete d q a) := by
  intro δ hδ
  apply (h δ hδ).mono
  rintro X ⟨D,hD,hd⟩
  exact ⟨D,clear_depleted hD q,hd⟩

end Arithmetic
end MockCoefficients
