module
public import Taylor
@[expose] public section
noncomputable section
namespace PrimeBands
open Real Filter MeasureTheory Set

namespace LocalData

variable {E : LocalData} {Λ d c γ : ℕ → ℝ}

/-- The prime-square contribution is handled before taking the difference
of the two cutoff conventions. -/
theorem second_change (hn : 0 < E.N) (hl : ClassicalCoeff Λ) (hr : E.Rankin d)
    (hΛ : PNT Λ) (hd : PNT d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a b : ℝ, 1 ≤ a → a ≤ b →
      |logSum E.second b - logSum E.second a - (b-a)| ≤ K/a := by
  obtain ⟨K,hk,h⟩ := (hΛ.combine hd).reciprocals
  obtain ⟨L,hL,h'⟩ := (hr.moment hn hl).variation
  refine ⟨K+L,by positivity,fun a b ha hab => ?_⟩
  have hi := h' a b ha hab
  rw [logSum_sub,logSum_sub] at hi
  rw [add_div,abs_le]
  constructor <;> linarith [abs_le.mp (h a b ha hab),abs_le.mp hi]

theorem compare_coeff (he : E.Euler c) (hl : ClassicalCoeff Λ) (hr : E.Rankin d)
    (hΛ : PNT Λ) (hd : PNT d) :
    ∃ K : ℝ, 0 ≤ K ∧ Variation (fun y => logSum E.coeff y - logSum c y) K := by
  obtain ⟨K,hk,h⟩ := second_change he.conductor hl hr hΛ hd
  obtain ⟨L,hL,h₁⟩ := (E.product_moment he.conductor).variation
  obtain ⟨M,hM,h₂⟩ := he.moment.variation
  refine ⟨K/2+2*K+L+M,by positivity,fun a b ha hab => ?_⟩
  have ha' : 1 ≤ a := by linarith
  have hp := h₁ a b ha' hab
  have hs := h₂ a b ha' hab
  have hq := h (a/2) (b/2) (by linarith) (by linarith)
  rw [show K/(a/2) = 2*(K/a) by ring] at hq
  simp only [logSum_sub,logSum_mul,liftSq_eq] at hp hs
  rw [show (K/2+2*K+L+M)/a = (K/a)/2 + 2*(K/a) + L/a + M/a by ring,abs_le]
  constructor <;> linarith only [abs_le.mp (h a b ha' hab),abs_le.mp hq,
    abs_le.mp hp,abs_le.mp hs]

theorem comparison {C B : ℝ} {r : ℕ} {Z : Counts γ} {U : ℝ → ℝ}
    (hc : 0 < C) (hu : Z.Series U) (hint : IntegratedIdentity γ c r B)
    (he : E.Euler c) (hl : ClassicalCoeff Λ) (hr : E.Rankin d)
    (hΛ : PNT Λ) (hd : PNT d) (hs : OffExceptional (ratio E.product C r)) :
    ∃ K : ℝ, 0 ≤ K ∧ Sharp E.product U C r K := by
  obtain ⟨L,hL,h⟩ := compare_coeff he hl hr hΛ hd
  exact sharp_from_variation E hc hu hint hs hL h

/-- Both conclusions of Theorem 10, including the signed series and
nonconstancy of the second-order coefficient. -/
theorem mean_theorem {C B : ℝ} {r : ℕ} (Z : Counts γ) (hc : 0 < C)
    (hint : IntegratedIdentity γ c r B)
    (he : E.Euler c) (hl : ClassicalCoeff Λ) (hr : E.Rankin d)
    (hΛ : PNT Λ) (hd : PNT d) (hs : OffExceptional (ratio E.product C r)) :
    MeanLaw (ratio E.product C r) γ := by
  obtain ⟨U,hu⟩ := Z.series_exists
  obtain ⟨K,hk,h⟩ := comparison hc hu hint he hl hr hΛ hd hs
  exact hu.mean E hc r hk h

end LocalData
end PrimeBands
