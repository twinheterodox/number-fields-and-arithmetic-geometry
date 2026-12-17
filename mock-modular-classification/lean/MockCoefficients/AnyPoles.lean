module

public import MockCoefficients.ResidueAbundance

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Eigenforms
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight
open Finset Filter UpperHalfPlane
open scoped Classical ComplexConjugate ModularForm Modular
variable {r M N : ℕ}

open Arithmetic Jet Arcs Coordinates Projection Filter
variable {q w d a : ℕ} {F G : ℂ → ℂ} {K : IntermediateField ℚ ℂ}
variable (P : ∀ r, ∀ s : Weight.Newform r, PrimitivePlane s)

theorem densityClaims.first {x : ℕ → ℂ} (h : densityClaims x 1 0) :
    (∀ n, x n ∈ algs) ∨ Density.Abundant (Density.transcends x) := by
  obtain ⟨_,_,⟨_,ha⟩|⟨_,ht⟩⟩ := h
  · exact .inl fun n => mem_algebraicClosure_iff.mpr
      (ha (n+1) (Nat.succ_pos n) (by simp [Nat.ModEq,Nat.mod_one]))
  exact .inr (ht.mono fun _ _ he => he.2)

theorem dichotomy (h : Maass M r F G) (c : CuspData w d F G)
    (hp : Polar algs (-(r:ℤ)) (restrictH F))
    (hself : ∀ s : Weight.Newform r, SelfCM s → CM s) (hk : algs ≤ K)
    (hi : AlgebraicIndependent K (ratio (P r) (N := (w*M)^2))) (hz : primeZeros r) :
    (∀ n, Arithmetic.sequence w d r F G n ∈ algs) ∨
      Density.Abundant (Density.transcends (Arithmetic.sequence w d r F G)) := by
  let u : Member := ⟨r,M,w,d,F,G,h,c,hp⟩
  have hw : 0 < w := by exact_mod_cast c.width
  let := (⟨(mul_pos hw h.level).ne'⟩ : NeZero (w*M))
  have hu : Fits (w*M) u := ⟨dvd_mul_left ..,dvd_mul_right ..⟩
  exact (member_density P u hu hself hk hi hz one_pos 0).first

theorem general_density (h : Maass M r F G) (c : CuspData w d F G)
    (hq : 0 < q) (a : ℕ) (hself : ∀ s : Weight.Newform r, SelfCM s → CM s)
    (hk : algs ≤ K) (hi : AlgebraicIndependent K (ratio (P r) (N := (w*(M*q^2))^2)))
    (hz : primeZeros r) :
    (∀ n : ℕ, 0 < n → n ≡ a [MOD q] → positivePart w d r F G n ∈ algs) ∨
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ X : ℕ in atTop,
        δ ≤ Density.relativeFreq q a (Density.transcends (Arithmetic.sequence w d r F G)) X := by
  suffices he : (∀ n : ℕ, 0 < n → n ≡ a [MOD q] → positivePart w d r F G n ∈ algs) ∨
      Density.Abundant (Density.along q a (Density.transcends (Arithmetic.sequence w d r F G))) from
    he.imp_right fun ht => ht.relative (Q := fun n => n ≡ a [MOD q]) fun _ _ hn => hn.1
  by_cases hp : Polar algs (-(r:ℤ)) (restrictH (project w q a F))
  · obtain ⟨e,b⟩ := residue_data h c hq a
    rcases dichotomy P (h.projected hq w a) b hp hself hk hi hz with ha|ht
    · exact .inl ((algebraic_residue_iff h c hq b).mp ha)
    exact .inr (ht.mono fun _ hn => (residue_trans h c hq b hn).mp)
  exact .inr (polar_progression h c hq hp)

end Eigenforms
end MockCoefficients
