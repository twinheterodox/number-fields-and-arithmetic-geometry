module

public import MixedDerivatives.Selection

@[expose] public section
noncomputable section
namespace MixedDerivatives
open Finset

variable {ι R : Type*} [Fintype ι] [CommRing R]

def traceForm (x z : ι → R) (j : ℕ) (X : ι → R) : R :=
  ∑ t, z t * x t^(j-1) * X t

variable {p N j a : ℕ} [IsDomain R] [CharP R p]

theorem expanded_cartier (hp : p.Prime) (ho : Odd p) (D : Derivation ℤ R R)
    (x z : ι → R) (hz : ∀ t, z t^2 * (x t^N-1) = 1) (hj : 1 ≤ j) :
    traceForm x z j (D^[p] ∘ x) - D^[p-1] (traceForm x z j (D ∘ x)) =
      ∑ i ∈ range ((p-1)/2+1),
        if p ∣ j+i*N then bcoef ((p-1)/2) i *
          traceForm x z ((j+i*N)/p) (D ∘ x)^p else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hb (i : ℕ) : D (bcoef ((p-1)/2) i) = 0 := by
    simp [bcoef, Derivation.leibniz]
  unfold traceForm
  simp only [fun t => numerator (x t) (z t) (hz t) ho hj, sum_mul, Function.comp_apply,
    derivative_sum,← sum_sub_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  simp only [mul_assoc (bcoef _ i),const_rule D (hb i),← mul_sub,
    fixed_part hp D _ _ _ (show 0 < j+i*N by omega)]
  split
  · simp only [sum_pow_char, mul_sum]
  · simp

theorem trace_cartier (hp : p.Prime) (ho : Odd p) (D : Derivation ℤ R R)
    (x z : ι → R) (hz : ∀ t, z t^2 * (x t^N-1) = 1)
    (hn : N < p) (hn' : Odd N) (hj : 1 ≤ j) (hj' : j < N)
    (hD : ∀ r : ℕ, 1 ≤ r → 2*r < N → traceForm x z r (D ∘ x) = if r = a then 1 else 0) :
    traceForm x z j (D^[p] ∘ x) - D^[p-1] (traceForm x z j (D ∘ x)) =
      ZMod.castHom (dvd_refl p) R (coeff p N j a) := by
  rw [expanded_cartier hp ho D x z hz hj]
  let m := (p-1)/2
  have hn₀ : 0 < N := by omega
  have he (i : ℕ) (hi : i ≤ m) :
      (if p ∣ j+i*N then bcoef m i * traceForm x z ((j+i*N)/p) (D ∘ x)^p else 0) =
      if j+i*N = p*a then bcoef m i else 0 := by
    by_cases hd : p ∣ j+i*N
    · obtain ⟨hr,hr'⟩ := index_small hn hn' hj' hj hi hd
      have hh : (j+i*N)/p = a ↔ j+i*N = p*a :=
        ⟨fun h => by rw [← h,Nat.mul_div_cancel' hd],fun h => by rw [h,Nat.mul_div_cancel_left _ hp.pos]⟩
      rw [ite_eq_left hd,hD _ hr hr']
      simp only [hh]
      split <;> simp [hp.ne_zero]
    · have h : j+i*N ≠ p*a := fun e => hd ⟨a,e⟩
      simp [h,hd]
  rw [sum_congr rfl (fun i hi => he i (Nat.le_of_lt_succ (mem_range.mp hi)))]
  by_cases ht : ∃ t ≤ m, j+t*N = p*a
  · obtain ⟨t,ht,h⟩ := ht
    rw [sum_eq_single_of_mem t (mem_range.mpr (Nat.lt_succ_of_le ht)),ite_eq_left h,
      select_index hn₀ ht h]
    · simp [bcoef,m]
    intro i _ hi
    exact ite_eq_right (fun he => hi (Nat.eq_of_mul_eq_mul_right hn₀ (Nat.add_left_cancel (he.trans h.symm))))
  push Not at ht
  rw [zero_other ht,map_zero]
  exact sum_eq_zero fun i hi => ite_eq_right (ht i (Nat.le_of_lt_succ (mem_range.mp hi)))

end MixedDerivatives
