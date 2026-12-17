module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Galois
public import Mathlib.NumberTheory.ArithmeticFunction.Defs

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Eigenforms
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight
open Finset Filter UpperHalfPlane
open scoped Classical ComplexConjugate ModularForm Modular
variable {r M N : ℕ}

def coeffs (f : Weight.Newform r) : ArithmeticFunction ℂ := ⟨f.a, f.a_zero⟩

theorem coeffs_mul (f : Weight.Newform r) {m n : ℕ} (h : m.Coprime n) :
    f.a (m*n) = f.a m * f.a n := by
  obtain rfl|hm := Nat.eq_zero_or_pos m
  · simp [Weight.Newform.a_zero]
  obtain rfl|hn := Nat.eq_zero_or_pos n
  · simp [Weight.Newform.a_zero]
  simpa [Nat.Coprime.gcd_eq_one h] using (f.hecke m n hm hn).symm

theorem multiplicative (f : Weight.Newform r) : (coeffs f).IsMultiplicative :=
  ⟨f.a_one, fun h => coeffs_mul f h⟩

theorem separate (hM : 0 < M) {f g : Weight.Newform r} (h : f ≠ g) :
    ∃ n : ℕ, 0 < n ∧ n.Coprime M ∧ f.a n ≠ g.a n := by
  by_contra! e
  apply h
  apply Weight.Theory.assemblyStep.strong
  filter_upwards [eventually_coprime hM] with p hp hp'
  have h₁ := e p hp'.pos (hp hp')
  have h₂ := e (p^(0+2)) (pow_pos hp'.pos _) ((hp hp').pow_left _)
  rw [f.ppow hp',g.ppow hp',pow_zero,pow_one,f.a_one,g.a_one,h₁,mul_one,mul_one] at h₂
  exact ⟨h₁,mul_left_cancel₀ (pow_ne_zero _ (by exact_mod_cast hp'.ne_zero : (p:ℂ) ≠ 0))
    (sub_right_injective h₂)⟩

/-- The normalized systems stay independent after dropping every
coefficient whose index meets a prescribed finite set of primes. -/
theorem away_independent {ι : Type} {s : Finset ι} {i : ι} (hi : i ∈ s)
    (f : ι → Weight.Newform r) (hf : Set.InjOn f ↑s) (c : ι → ℂ) (hM : 0 < M)
    (he : ∀ n : ℕ, 0 < n → n.Coprime M → ∑ j ∈ s, c j * (f j).a n = 0) :
    c i = 0 := by
  induction s using Finset.strongInductionOn generalizing c M with
  | _ s ih =>
    by_cases e : ∀ j ∈ s, j = i
    · have hs : s = {i} := by
        ext j
        simp only [mem_singleton]
        exact ⟨e j,fun h => h.symm ▸ hi⟩
      simpa [hs,Weight.Newform.a_one] using he 1 one_pos (Nat.coprime_one_left _)
    push Not at e
    obtain ⟨j,hj,hji⟩ := e
    obtain ⟨q,hq,hq',hne⟩ := separate hM (show f i ≠ f j from
      fun h => hji (hf hj hi h.symm))
    let b (k : ι) := c k * ((f k).a q - (f j).a q)
    have hb : b i = 0 := by
      apply ih (s.erase j) (erase_ssubset hj) (mem_erase.mpr ⟨Ne.symm hji,hi⟩)
        (hf.mono (erase_subset j s)) b (Nat.mul_pos hq hM)
      intro n hn hc
      obtain ⟨hc₁,hc₂⟩ := Nat.coprime_mul_iff_right.mp hc
      have hcut := sum_erase_add s (fun k => b k * (f k).a n) hj
      rw [show b j = 0 by simp [b],zero_mul,add_zero] at hcut
      rw [hcut]
      calc
        _ = ∑ k ∈ s, (c k * (f k).a (q*n) - c k * (f k).a n * (f j).a q) := by
          refine sum_congr rfl fun k _ => ?_
          rw [coeffs_mul _ hc₁.symm]
          unfold b
          ring
        _ = 0 := by
          rw [sum_sub_distrib,← sum_mul,he _ (Nat.mul_pos hq hn) (hq'.mul_left hc₂),
            he _ hn hc₂,zero_mul,sub_zero]
    exact (mul_eq_zero.mp hb).resolve_right (sub_ne_zero.mpr hne)

end Eigenforms
end MockCoefficients
