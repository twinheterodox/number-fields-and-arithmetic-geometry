module

public import MockCoefficients.OneActive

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
variable {w d e m : ℕ} {F G : ℂ → ℂ} {K : IntermediateField ℚ ℂ}
variable [NeZero N] {g : CuspSpace N r} {i : Copy r N}

def firstRatio (K : IntermediateField ℚ ℂ) (a : ℕ → ℂ) (s : Weight.Newform r) : Prop :=
  Transcendental K (a 0) ∧ (∀ n, a n ∉ algs ↔ s.a (n+1) ≠ 0) ∧
    ∀ n, ∃ u v : ℂ, u ∈ algs ∧ v ∈ algs ∧ a n = u + v * a 0

theorem rankClaims.single {a a' : ℕ → ℂ} {y : ActiveClass g → ℂ}
    (h : rankClaims K algs a a' g y) (hk : algs ≤ K)
    (hg : oneActive g i) (hn : ¬ CM i.f)
    (he : ∀ n, a' (i.d*(n+1)-1) = a n) : firstRatio K a i.f := by
  obtain ⟨inst,_,hy,b,B,_,hs,hb,_⟩ := h
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hb
  obtain ⟨j,hj⟩ := hg.unique hn
  let t (n : ℕ) := i.d*(n+1)-1
  let w := MockCoefficients.weight r
  let u (n : ℕ) := b (t n) / w (t n)
  let v (n : ℕ) := cuspRows N r (B j) (t n) / w (t n)
  have hu (n : ℕ) : u n ∈ algs := algs.div_mem (h₁ _) (h₂ _)
  have hv (n : ℕ) : v n ∈ algs := algs.div_mem (h₄ _ j) (h₂ _)
  have hz (n : ℕ) : v n ≠ 0 ↔ i.f.a (n+1) ≠ 0 := by
    rw [← hg.row hs j n]
    exact ⟨fun hv he => hv (by unfold v t; rw [he,zero_div]),fun he => div_ne_zero he (h₃ _)⟩
  have h0 : v 0 ≠ 0 := (hz 0).mpr (by simp [i.f.a_one])
  have hh (n : ℕ) : a n = u n + v n*y j := by
    have ha := h₅ (t n)
    rw [Finset.sum_eq_single_of_mem j (mem_univ j) (fun k _ hne => (hne (hj k)).elim),
      he n] at ha
    unfold u v w
    rw [div_mul_eq_mul_div,← add_div,← ha,mul_div_cancel_left₀ _ (h₃ _)]
  obtain ⟨htr,ht,hs'⟩ := one_class hk (hy.transcendental j) hu hv h0 hh
  exact ⟨htr,fun n => (ht n).trans (hz n),hs'⟩

end Eigenforms
end MockCoefficients
