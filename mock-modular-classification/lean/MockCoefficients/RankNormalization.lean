module

public import MockCoefficients.PrimitiveRank

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Eigenforms
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight
open Finset Filter UpperHalfPlane
open scoped Classical ComplexConjugate ModularForm Modular
variable {r M N : ℕ}

open Arithmetic Jet Arcs Coordinates
variable {m w d : ℕ} {F G : ℂ → ℂ} {K : IntermediateField ℚ ℂ}
variable (P : ∀ s : Weight.Newform r, PrimitivePlane s) [NeZero N]

variable {a a' : ℕ → ℂ} {E : IntermediateField ℚ ℂ} {e : ℕ}

theorem rankClaims.transfer {g : CuspSpace N r} {y : ActiveClass g → ℂ}
    (h : rankClaims K E a' a' g y) (hk : algs ≤ K)
    (hf : generated algs a' = generated algs a) :
    rankClaims K E a a' g y := by
  obtain ⟨inst,he,hy,b,B,hl,hs,hb,hr⟩ := h
  have ha := hf.symm.trans he
  refine ⟨inst,ha,hy,b,B,hl,hs,hb,fun hE => ?_⟩
  rw [hE] at ha
  exact ⟨degree_transfer ha (restrict_independence hk hy),
    degree_transfer (gen_extend hk ha) hy,(hr hE).2.2⟩

omit [NeZero N] in
theorem sparse_equiv (h : Maass m r F G) (c : CuspData w d F G) (hw : w ∣ m)
    (b : CuspData 1 e (dilate m F) (newShadow m r G)) :
    generated algs (sequence 1 e r (dilate m F) (newShadow m r G)) =
      generated algs (sequence w d r F G) := by
  obtain ⟨t,rfl⟩ := hw
  exact sparse_field h c (by simpa using b) algs

omit [NeZero N] in
theorem sparse_polar (h : Maass m r F G) :
    Polar algs (-(r:ℤ)) (restrictH (dilate m F)) ↔ Polar algs (-(r:ℤ)) (restrictH F) := by
  rw [← polar_eq_algs (dilate_maass h),← polar_eq_algs h,field_dilate h.level]

omit [NeZero N] in
theorem constant_criterion [NeZero (m^2)] (h : Maass m r F G) (c : CuspData w d F G)
    (g : CuspSpace (m^2) r) (hg : restrictH (newShadow m r G) = (g : ℍ → ℂ))
    (hc : (∀ n, sequence w d r F G n ∈ algs) ↔ Polar algs (-(r:ℤ)) (restrictH F) ∧ onlyCM g) :
    (∀ n, positivePart w d r F G n ∈ algs) ↔
      Polar algs (-(r:ℤ)) (restrictH F) ∧ onlyCM g ∧
        (r = 0 → positivePart w d r F G 0 ∈ algs) := by
  constructor
  · intro ha
    have hh := hc.mp fun n => ha (n+1)
    exact ⟨hh.1,hh.2,fun _ => ha 0⟩
  rintro ⟨hp,ht,h₀⟩ (_|n)
  · rcases Nat.eq_zero_or_pos r with hr|hr
    · exact h₀ hr
    exact cm_constant hr h c dvd_rfl hp g hg.symm ht
  exact hc.mpr ⟨hp,ht⟩ n

end Eigenforms
end MockCoefficients
