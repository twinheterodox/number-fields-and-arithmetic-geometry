module

public import MockCoefficients.FrameConclusion

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace FrameSpan
open Finset Function
open scoped Classical

open Arcs Jet Arithmetic Monodromy Coordinates UpperHalfPlane
open Filter
open Real (log)
variable {M w d r : ℕ} {F G : ℂ → ℂ}

theorem least_denominator (h : Maass M r F G) (c : CuspData w d F G)
    (ha : ∀ n : ℕ, 0 < n → positivePart w d r F G n ∈ algs) (X : ℕ) :
    IsLeast {D | Denom.Clears (positivePart w d r F G) X D}
      (Denom.least (positivePart w d r F G) X) := by
  obtain ⟨L,hL,hb⟩ := jet_bound h c
  have he : Denom.Clears (Denom.jet (r+1) w (positivePart w d r F G)) X L :=
    ⟨hL,fun n hn => hb n (ha n (Finset.mem_Icc.mp hn).1)⟩
  exact ⟨(Denom.minimal (Denom.clear_all (by exact_mod_cast c.width) he)).1,
    fun _ hd => (Denom.minimal hd).2⟩

theorem denominator_theorem (h : Maass M r F G) (c : CuspData w d F G)
    (ha : ∀ n : ℕ, 0 < n → positivePart w d r F G n ∈ algs)
    (hg : restrictH G ≠ 0) :
    let A := Denom.least (positivePart w d r F G)
    (∀ X : ℕ, IsLeast {D : ℕ | 0 < D ∧ ∀ n ∈ Icc 1 X,
      IsIntegral ℤ ((D:ℂ) * positivePart w d r F G n)} (A X)) ∧
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      c * X ≤ log (A X) ∧ log (A X) ≤ C * X :=
  ⟨least_denominator h c ha,nonzero_denominator h c ha hg⟩

end FrameSpan
end MockCoefficients
