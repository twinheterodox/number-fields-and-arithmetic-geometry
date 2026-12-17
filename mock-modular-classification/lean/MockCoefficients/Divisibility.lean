module

public import MockCoefficients.Density

@[expose] public section
noncomputable section
namespace MockCoefficients
open Finset Function


namespace Density
open Filter
open scoped Classical

def Thin (T : Set ℕ) : Prop :=
  Summable (T.indicator fun d => (1 : ℝ) / d)

variable {T : Set ℕ} {P : ℕ → Prop}

theorem Thin.tail (h : Thin T) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ℕ, (↑s : Set ℕ) ⊆ T ∧
      ∀ t : Finset ℕ, (↑t : Set ℕ) ⊆ T \ ↑s → ∑ d ∈ t, (1:ℝ) / d ≤ ε := by
  obtain ⟨v,hv⟩ := summable_iff_vanishing_norm.mp h ε hε
  refine ⟨v.filter (· ∈ T),fun _ hx => (mem_filter.mp hx).2,fun t ht => ?_⟩
  have hd : Disjoint t v := disjoint_left.mpr fun d h₁ h₂ =>
    (ht h₁).2 (mem_filter.mpr ⟨h₂,(ht h₁).1⟩)
  have e : ∑ d ∈ t, (1:ℝ) / d = ∑ d ∈ t, T.indicator (fun d => (1:ℝ)/d) d :=
    sum_congr rfl fun _ hx => (Set.indicator_of_mem (ht hx).1 (fun d => (1:ℝ)/d)).symm
  rw [e]
  exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using (hv t hd).le)

/-- A residue and a possibly infinite list of divisibility tests
determine membership. Only the reciprocal mass of the tests is needed. -/
theorem of_divisibility (hp : ∀ d ∈ T, 0 < d) (hs : Thin T)
    (h : ∀ s : Finset ℕ, (↑s : Set ℕ) ⊆ T → ∃ a : ℕ, 0 < a ∧
      ∀ n m : ℕ, 0 < n → 0 < m → n ≡ m [MOD a] →
      (∀ d ∈ T, d ∣ n → d ∈ s) →
      (∀ d ∈ T, d ∣ n ↔ d ∣ m) → (P n ↔ P m)) : Approx P := by
  intro ε hε
  obtain ⟨s,hst,ht⟩ := hs.tail hε
  obtain ⟨a,ha,h⟩ := h s hst
  let D := a * ∏ d ∈ s, d
  have hd : 0 < D := Nat.mul_pos ha (prod_pos fun d h => hp d (hst h))
  let Q (n : ℕ) := ∃ m : ℕ, 0 < m ∧ n ≡ m [MOD D] ∧
    (∀ d ∈ T \ ↑s, ¬ d ∣ m) ∧ P m
  refine ⟨Q,D,hd,?_,?_⟩
  · intro n
    simp only [Q, Nat.ModEq, Nat.add_mod_right]
  filter_upwards [eventually_ge_atTop 1] with X hX
  refine sieve (T := T \ ↑s) (fun d hd => hp d hd.1) hX (fun n hn _ => ?_) ht
  by_cases e : ∃ d ∈ T \ ↑s, d ∣ n
  · exact Or.inr e
  push Not at e
  refine Or.inl ⟨fun hn' => ⟨n,hn,.refl _,e,hn'⟩,?_⟩
  rintro ⟨m,hm,hmod,hm',hmP⟩
  refine (h n m hn hm (hmod.of_dvd (dvd_mul_right ..)) ?_ ?_).mpr hmP
  · exact fun d hdt hdv => by_contra fun hds => e d ⟨hdt,hds⟩ hdv
  intro d hd'
  by_cases hds : d ∈ s
  · exact hmod.dvd_iff (dvd_mul_of_dvd_right (dvd_prod_of_mem id hds) _)
  exact iff_of_false (e d ⟨hd',hds⟩) (hm' d ⟨hd',hds⟩)

end Density

end MockCoefficients
