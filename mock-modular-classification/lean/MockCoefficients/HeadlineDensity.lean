module

public import MockCoefficients.HeadlineInputs

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Headline
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight
open Arcs Jet Coordinates Arithmetic Eigenforms Period
open Finset Filter UpperHalfPlane CongruenceSubgroup IntermediateField
open scoped Classical ComplexConjugate ModularForm Modular MatrixGroups
variable {r M N w d : ℕ} {F G : ℂ → ℂ}

open Projection

theorem algebraic_or_abundant (P : ∀ s : Weight.Newform r, PlaneInput s)
    (hd : degreeInput P) (hs : ∀ s : Weight.Newform r, SelfCM s → CM s)
    (hz : primeZeros r) (h : Maass M r F G) (c : CuspData w d F G)
    (hp : Polar algs (-(r:ℤ)) (restrictH F)) :
    (∀ n, Arithmetic.sequence w d r F G n ∈ algs) ∨
      Density.Abundant (Density.transcends (Arithmetic.sequence w d r F G)) := by
  have hw : 0 < w := by exact_mod_cast c.width
  let : NeZero (w*M) := ⟨(mul_pos hw h.level).ne'⟩
  have hm := raise_level h hw
  have hk : algs ≤ piField := le_sup_left
  obtain ⟨e,g,hb,_,hr,_⟩ := period_rank (planes P) hs hk (independence P hd) hm c
    (dvd_mul_right _ _)
  rw [(polar_eq_algs h).mpr hp] at hr
  exact (original_density one_pos 0 hm c hb (fun _ hq b => hr.density hk hs hz hq b)).first

theorem progression_density (P : ∀ s : Weight.Newform r, PlaneInput s) (hd : degreeInput P)
    (hs : ∀ s : Weight.Newform r, SelfCM s → CM s) (hz : primeZeros r)
    (h : Maass M r F G) (c : CuspData w d F G) {q : ℕ} (hq : 0 < q) (a : ℕ) :
    (∀ n : ℕ, 0 < n → n ≡ a [MOD q] → positivePart w d r F G n ∈ algs) ∨
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ X : ℕ in atTop,
        δ ≤ Density.relativeFreq q a (Density.transcends (Arithmetic.sequence w d r F G)) X := by
  suffices he : (∀ n : ℕ, 0 < n → n ≡ a [MOD q] → positivePart w d r F G n ∈ algs) ∨
      Density.Abundant (Density.along q a (Density.transcends (Arithmetic.sequence w d r F G))) from
    he.imp_right fun ht => ht.relative (Q := fun n => n ≡ a [MOD q]) fun _ _ hn => hn.1
  by_cases hp : Polar algs (-(r:ℤ)) (restrictH (project w q a F))
  · obtain ⟨e,b⟩ := residue_data h c hq a
    rcases algebraic_or_abundant P hd hs hz (h.projected hq w a) b hp with ha|ht
    · exact .inl ((algebraic_residue_iff h c hq b).mp ha)
    exact .inr (ht.mono fun _ hn => (residue_trans h c hq b hn).mp)
  exact .inr (polar_progression h c hq hp)

end Headline
end MockCoefficients
