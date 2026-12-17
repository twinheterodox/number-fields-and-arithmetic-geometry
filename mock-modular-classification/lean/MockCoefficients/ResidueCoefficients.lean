module

public import MockCoefficients.ZeroShadow
public import MockCoefficients.ResidueSeries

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


open Jet Coordinates Projection
variable {M r w d e q a : ℕ} {F G : ℂ → ℂ}

theorem period_row [NeZero w] {b : ℕ → ℂ} (h : FourierAt w d F b) (n : ℕ) :
    rows w (restrictH F) n = b (n+d) := by
  simpa using (entry_rows h.expansion (n+d)).symm.trans (h.coeff _)

theorem actual_jet [NeZero w] (h : WithShadow r F G) (c : CuspData w d F G) (n : ℕ) :
    rows w (restrictH (bol r F)) n = ((n:ℂ)/w)^(r+1) * positivePart w d r F G n := by
  simpa only [Nat.cast_add,add_sub_cancel_right,Complex.ofReal_natCast,positivePart] using
    period_row (c.bol_series h) n

theorem project_coefficient (h : WithShadow r F G) (c : CuspData w d F G) (hq : 0 < q)
    (b : CuspData w e (project w q a F) (projectedShadow w q a G)) {n : ℕ} (hn : 0 < n) :
    positivePart w e r (project w q a F) (projectedShadow w q a G) n =
      if n ≡ a [MOD q] then positivePart w d r F G n else 0 := by
  have hw : 0 < w := by exact_mod_cast c.width
  let : NeZero w := ⟨hw.ne'⟩
  have hj := period_row (projected_series h c hq a) n
  rw [actual_jet (h.projected w q a) b] at hj
  have he : n+d ≡ a+d [MOD q] ↔ n ≡ a [MOD q] :=
    ⟨Nat.ModEq.add_right_cancel' d,Nat.ModEq.add_right d⟩
  simp only [he,Nat.cast_add,add_sub_cancel_right] at hj
  apply mul_left_cancel₀ (show ((n:ℂ)/w)^(r+1) ≠ 0 from pow_ne_zero _ (div_ne_zero
    (by exact_mod_cast hn.ne') (by exact_mod_cast hw.ne')))
  rw [hj]
  split <;> simp [positivePart]

theorem residue_data (h : Maass M r F G) (c : CuspData w d F G) (hq : 0 < q) (a : ℕ) :
    ∃ e, CuspData w e (project w q a F) (projectedShadow w q a G) :=
  at_infinity (h.projected hq w a) (by exact_mod_cast c.width)
    (fun _ hz => project_period c q a hz)

theorem residue_zero (h : Maass M r F G) (c : CuspData w d F G) (hq : 0 < q)
    (hp : Polar algs (-(r:ℤ)) (restrictH F))
    (hz : ∀ n, n+a ≡ 0 [MOD q] → shadowCoeff w G n = 0) :
    ∃ D : ℕ, 0 < D ∧ ∀ n : ℕ, 0 < n → n ≡ a [MOD q] →
      positivePart w d r F G n ∈ algs ∧
      IsIntegral ℤ ((D:ℂ) * positivePart w d r F G n) := by
  obtain ⟨e,b⟩ := residue_data h c hq a
  have hg := (reverse_zero h.toWithShadow c hq a).mpr hz
  obtain ⟨D,hD,hd⟩ := zero_shadow_denominator (h.projected hq w a) b hg
    (Coordinates.projected hp le_rfl w q a)
  refine ⟨D,hD,fun n hn ha => ?_⟩
  have he := hd n hn
  rwa [project_coefficient h.toWithShadow c hq b hn,ite_eq_left ha] at he

end Arithmetic
end MockCoefficients
