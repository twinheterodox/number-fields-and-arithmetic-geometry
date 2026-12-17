module

public import MockCoefficients.TaylorGeometry

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Minors
open Finset Function Matrix Module
open scoped Classical

open PowerSeries Arithmetic Jet Monodromy Real Filter Arcs Coordinates
variable {K : Type} [Field K] [NumberField K] {w d M r q C : ℕ}
variable {f : PowerSeries K} {v : (PowerSeries (IntegralPart K))ˣ}
variable {σ : K →+* ℂ} {F G : ℂ → ℂ}

theorem denominator_of_bounds (h : Maass M r F G) (c : CuspData w d F G)
    (ha : ∀ n : ℕ, 0 < n → positivePart w d r F G n ∈ algs)
    {hw : w ≠ 0} (hq : q.Prime) (ho : q.Coprime 2)
    (hv : constantCoeff v.val = 1)
    (hf : ∀ n, σ (coeff n f) = inverseBolCoeff w d 0 (multiplied w d r F G) n)
    (hC : 0 < C) (ht : Multiplicity hw r d q C f) (hs : SpanBound σ hw r d q C v f) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      c * X ≤ log (Denom.least (positivePart w d r F G) X) ∧
      log (Denom.least (positivePart w d r F G) X) ≤ C * X := by
  obtain ⟨b,m,A,hb,hm,hA,hB,he⟩ := choose_scale r hC hq.two_le
  have hq' := hq.pos
  have hm' : 0 < m := by rw [hm]; positivity
  have : Nonempty (Window r m) := ⟨⟨⟨0,by omega⟩,⟨0,Nat.succ_pos _⟩⟩⟩
  obtain ⟨ρ,hr,hl,hgap⟩ := gap_radius (A := (A:ℝ)) hw (by exact_mod_cast hA) he
  exact theta_denominator hw hr hl h c ha (removed_primitive σ hf q) height_bound
    (mul_pos (by decide : 0 < 4) hm') hq' hgap
    (window_estimates hq ho hv hf hC hb hm (by omega) hB ht hs)

end Minors
end MockCoefficients
