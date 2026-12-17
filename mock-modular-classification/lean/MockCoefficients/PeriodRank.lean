module

public import MockCoefficients.RankNormalization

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

omit [NeZero N] in
theorem period_rank [NeZero (m^2)] (hself : ∀ s : Weight.Newform r, SelfCM s → CM s)
    (hk : algs ≤ K) (hind : AlgebraicIndependent K (ratio P (N := m^2)))
    (h : Maass m r F G) (c : CuspData w d F G) (hw : w ∣ m) :
    let a := sequence w d r F G
    let E := polarField (-(r:ℤ)) (restrictH F)
    let U := dilate m F
    let V := newShadow m r G
    ∃ (e : ℕ) (g : CuspSpace (m^2) r), CuspData 1 e U V ∧ restrictH V = (g : ℍ → ℂ) ∧
      rankClaims K E a (sequence 1 e r U V) g (activeRatio P g) ∧
      ((∀ n, a n ∈ algs) ↔ Polar algs (-(r:ℤ)) (restrictH F) ∧ onlyCM g) ∧
      ((∀ n, positivePart w d r F G n ∈ algs) ↔
        Polar algs (-(r:ℤ)) (restrictH F) ∧ onlyCM g ∧
          (r = 0 → positivePart w d r F G 0 ∈ algs)) := by
  intro a E U V
  obtain ⟨e,he⟩ := unit_data h
  have hc : CuspData 1 e U V := by simpa [U,V] using he
  obtain ⟨g,hg⟩ := shadow_at_gamma1 (dilate_maass h) (dilate_invariant h)
  obtain ⟨hr,ha⟩ := primitive_rank P hself hk hind (dilate_maass h) (dilate_invariant h) hc g hg.symm
  have hf := sparse_equiv h c hw hc
  rw [field_dilate h.level] at hr
  have ht : (∀ n, a n ∈ algs) ↔ Polar algs (-(r:ℤ)) (restrictH F) ∧ onlyCM g := by
    rw [← gen_eq,hf,sparse_polar h] at ha
    rw [← gen_eq]
    exact ha
  exact ⟨e,g,hc,hg.symm,hr.transfer hk hf,ht,constant_criterion h c g hg.symm ht⟩

end Eigenforms
end MockCoefficients
