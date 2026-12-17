module

public import MockCoefficients.Degree
public import MockCoefficients.ClassProgressions

@[expose] public section
noncomputable section
namespace MockCoefficients
open Finset Function


namespace Density
open scoped Classical Topology
open Filter

theorem thin_family {J : Type} (s : Finset J) (B : J → Set ℕ)
    (hb : ∀ j, Thin (B j)) : Thin {p | ∃ j ∈ s, p ∈ B j} := by
  induction s using Finset.induction_on with
  | empty => simpa using thin_finset ∅
  | @insert j s _ ih =>
    rw [show {p | ∃ i ∈ insert j s, p ∈ B i} = B j ∪ {p | ∃ i ∈ s, p ∈ B i} by
      ext p
      simp]
    exact (hb j).union ih

/-- The positive series is stored starting at index zero. Count using the
actual exponents, so a residue test belongs to n and the coefficient to n−1. -/
def transcends (a : ℕ → ℂ) (n : ℕ) := Transcendental ℚ (a (n-1))

namespace TwistData
variable {ι J : Type} [Fintype ι] [Fintype J] {L : ι → Option J}
    {S : Finset ℕ} {A q : ℕ} (D : TwistData S A L) (w : ι → ℂ)
    {a b weight : ℕ → ℂ} {t : J → ℂ}

theorem test_expansion
    (he : expansion (algebraicClosure ℚ ℂ) a b weight (fun i => forms D.old L w (i+1)) t)
    (hi : AlgebraicIndependent (algebraicClosure ℚ ℂ) t) (n : ℕ) (hn : 0 < n) :
    transcends a n ↔ ∃ j, forms D.old L w n j ≠ 0 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  change ¬ IsAlgebraic ℚ (a i) ↔ _
  rw [← mem_algebraicClosure_iff,coefficient_test he (outside hi) i,not_forall]

theorem expansion_density (hs : ∀ p ∈ S, Nat.Prime p) (ha : 0 < A)
    (hb : ∀ j, Thin {p | Nat.Prime p ∧ D.rep j p = 0})
    (he : expansion (algebraicClosure ℚ ℂ) a b weight (fun i => forms D.old L w (i+1)) t)
    (hi : AlgebraicIndependent (algebraicClosure ℚ ℂ) t)
    (hq : 0 < q) (r : ℕ) :
    ∃ δ : ℝ, Tendsto (relativeFreq q r (transcends a)) atTop (𝓝 δ) ∧
      ((δ = 0 ∧ ∀ n, 0 < n → n ≡ r [MOD q] → IsAlgebraic ℚ (a (n-1))) ∨
        (0 < δ ∧ Abundant (along q r (transcends a)))) := by
  have ht := thin_family univ (fun j => {p | Nat.Prime p ∧ D.rep j p = 0}) hb
  have hd := D.dichotomy (B := {p | ∃ j ∈ (univ : Finset J), Nat.Prime p ∧ D.rep j p = 0})
    w hs ha (fun _ ⟨_,_,hp,_⟩ => hp.one_lt) ht
    (fun j _ hp _ hn hz => hn ⟨j,mem_univ j,hp,hz⟩) (D.test_expansion w he hi) hq r
  simpa only [transcends,Transcendental,not_not] using hd

end TwistData
end Density

end MockCoefficients
