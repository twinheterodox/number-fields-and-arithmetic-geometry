module

public import MockCoefficients.Thin

@[expose] public section
noncomputable section
namespace MockCoefficients
open Finset Function


namespace Density
open scoped Classical

variable {S : Finset ℕ} {B : Set ℕ} {p n m : ℕ}

def tests (S : Finset ℕ) (B : Set ℕ) := ↑S ∪ B ∪ powers

theorem pow_mem (hp : Nat.Prime p) {k : ℕ} (hk : 2 ≤ k) :
    p ^ k ∈ powers := by
  refine ⟨(p-2,k-2),?_⟩
  simp only [Nat.sub_add_cancel hp.two_le,Nat.sub_add_cancel hk]

theorem pow_test (hp : Nat.Prime p) {k : ℕ} (hk : 0 < k)
    (he : p ∈ S ∨ p ∈ B ∨ 2 ≤ k) : p ^ k ∈ tests S B := by
  by_cases h : 2 ≤ k
  · exact Or.inr (pow_mem hp h)
  rw [show k = 1 by omega,pow_one]
  exact Or.inl (he.imp_right fun hb => hb.resolve_right h)

/-- Only primes outside S and B with valuations zero or one can be
indistinguishable. -/
theorem valuations (hn : 0 < n) (hm : 0 < m)
    (h : ∀ d ∈ tests S B, d ∣ n ↔ d ∣ m) (hp : Nat.Prime p) :
    n.factorization p = m.factorization p ∨
      p ∉ S ∧ p ∉ B ∧ n.factorization p ≤ 1 ∧ m.factorization p ≤ 1 := by
  have same (k) (hk : 0 < k) (he : p ∈ S ∨ p ∈ B ∨ 2 ≤ k) :
      k ≤ n.factorization p ↔ k ≤ m.factorization p := by
    rw [← hp.pow_dvd_iff_le_factorization hn.ne', ← hp.pow_dvd_iff_le_factorization hm.ne']
    exact h _ (pow_test hp hk he)
  by_cases hx : p ∈ S ∨ p ∈ B
  · left
    have hh := fun k (hk : 0 < k) => same k hk (hx.imp_right Or.inl)
    exact le_antisymm (by by_cases h₁ : 0 < n.factorization p
                          · exact (hh _ h₁).mp le_rfl
                          · omega)
      (by by_cases h₂ : 0 < m.factorization p
          · exact (hh _ h₂).mpr le_rfl
          · omega)
  have h₂ := same 2 (by decide) (Or.inr (Or.inr le_rfl))
  by_cases he : 2 ≤ n.factorization p
  · have he' := h₂.mp he
    exact Or.inl (le_antisymm
      ((same _ (by omega) (Or.inr (Or.inr he))).mp le_rfl)
      ((same _ (by omega) (Or.inr (Or.inr he'))).mpr le_rfl))
  exact Or.inr ⟨fun hh => hx (.inl hh), fun hh => hx (.inr hh), by omega, by omega⟩

def part (S : Finset ℕ) (n : ℕ) := ∏ p ∈ S, p ^ n.factorization p

theorem part_eq (hn : 0 < n) (hm : 0 < m)
    (h : ∀ d ∈ tests S B, d ∣ n ↔ d ∣ m) (hs : ∀ p ∈ S, Nat.Prime p) :
    part S n = part S m := by
  refine prod_congr rfl fun p hp => ?_
  rw [(valuations hn hm h (hs _ hp)).resolve_right (fun he => he.1 hp)]

theorem part_dvd (hn : 0 < n) (hs : ∀ p ∈ S, Nat.Prime p)
    {s : Finset ℕ} (ht : ∀ d ∈ tests S B, d ∣ n → d ∈ s) :
    part S n ∣ (∏ d ∈ s, d) ^ S.card := by
  rw [← Finset.prod_const]
  apply prod_dvd_prod_of_dvd
  intro p hp
  by_cases he : n.factorization p = 0
  · simp [he]
  exact dvd_prod_of_mem id (ht _ (pow_test (hs _ hp) (Nat.pos_of_ne_zero he) (Or.inl hp))
    (((hs _ hp).pow_dvd_iff_le_factorization hn.ne').mpr le_rfl))

end Density


namespace Density
open scoped Classical

variable {J : Type} {S : Finset ℕ} {B : Set ℕ} {A : ℕ}
  {F : J → ℕ → ℂ} {C : J → ℕ → ℕ → ℂ} {n m : ℕ}

/-- Prime-power nonvanishing off the exceptional set. -/
def survives (S : Finset ℕ) (f : ℕ → ℂ) (n : ℕ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → p ∉ S → f (p ^ n.factorization p) ≠ 0

theorem survives_iff (hn : 0 < n) (hm : 0 < m)
    (h : ∀ d ∈ tests S B, d ∣ n ↔ d ∣ m)
    {f : ℕ → ℂ} (hu : f 1 ≠ 0) (hb : ∀ p : ℕ, Nat.Prime p → p ∉ S → p ∉ B → f p ≠ 0) :
    survives S f n ↔ survives S f m := by
  unfold survives
  refine forall_congr' fun p => forall_congr' fun hp => forall_congr' fun hps => ?_
  rcases valuations hn hm h hp with he | ⟨_,hpB,hn',hm'⟩
  · rw [he]
  have aux (k : ℕ) (hk : k ≤ 1) : f (p ^ k) ≠ 0 := by
    interval_cases k
    · simpa using hu
    · simpa using hb p hp hps hpB
  exact iff_of_true (aux _ hn') (aux _ hm')

/-- Simultaneous periodic classification at a progression. Each class
may have its own correction depending on the entire exceptional part.
The period in the complementary variable is uniform. -/
theorem class_approx (ha : 0 < A) (hs : ∀ p ∈ S, Nat.Prime p)
    (hb : ∀ p ∈ B, 0 < p) (ht : Thin B)
    (hu : ∀ j, F j 1 ≠ 0) (hf : ∀ j p, Nat.Prime p → p ∉ S → p ∉ B → F j p ≠ 0)
    (hc : ∀ j u m m', m ≡ m' [MOD A] → C j u m = C j u m')
    (r : ℕ) {q : ℕ} (hq : 0 < q) :
    Approx (fun n => n ≡ r [MOD q] ∧ ∃ j, C j (part S n) (n / part S n) ≠ 0 ∧
      survives S (F j) n) := by
  have hpos (d) (h : d ∈ tests S B) : 0 < d := by
    rcases h with (h|h)|h
    · exact (hs _ h).pos
    · exact hb _ h
    exact powers_pos _ h
  apply of_divisibility hpos (((thin_finset S).union ht).union thin_powers)
  intro s hst
  let D := (∏ d ∈ s, d) ^ S.card
  have hd : 0 < D := pow_pos (prod_pos fun d h => hpos d (hst h)) _
  refine ⟨D * A * q, Nat.mul_pos (Nat.mul_pos hd ha) hq,?_⟩
  intro n m hn hm hmod hmem h
  have hu' := part_eq hn hm h hs
  have hv := part_dvd hn hs hmem
  have hdiv : n / part S n ≡ m / part S n [MOD A] := by
    unfold Nat.ModEq
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self m]
    exact congrArg (· / part S n) (show n % (part S n * A) = m % (part S n * A) from
      hmod.of_dvd (dvd_mul_of_dvd_left (mul_dvd_mul hv (dvd_refl A)) q))
  have hmod' := hmod.of_mul_left (D*A)
  apply and_congr ⟨fun e => hmod'.symm.trans e, fun e => hmod'.trans e⟩
  refine exists_congr fun j => and_congr ?_ (survives_iff hn hm h (hu j) (hf j))
  rw [← hu',hc j _ _ _ hdiv]

end Density

end MockCoefficients
