module

public import MixedDerivatives.Contraction

@[expose] public section
noncomputable section
namespace MixedDerivatives
open Finset

variable {R : Type*} [CommRing R]

theorem derivative_sum {ι : Type*} (D : Derivation ℤ R R) (k : ℕ) (S : Finset ι)
    (f : ι → R) :
    D^[k] (∑ i ∈ S, f i) = ∑ i ∈ S, D^[k] (f i) := by
  induction k with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply',ih,map_sum]

def bcoef (m i : ℕ) : R := (-1:R)^(m-i) * m.choose i

theorem numerator {p N j : ℕ} (x z : R) (hz : z^2 * (x^N-1) = 1)
    (hp : Odd p) (hj : 1 ≤ j) :
    z * x^(j-1) = ∑ i ∈ range ((p-1)/2+1),
      bcoef ((p-1)/2) i * (z^p * x^(j+i*N-1)) := by
  let m := (p-1)/2
  have hp' : 2*m+1=p := by obtain ⟨u,rfl⟩ := hp; unfold m; omega
  have he : z^p * (x^N-1)^m = z := by
    rw [← hp',pow_succ',pow_mul,mul_assoc,← mul_pow,hz,one_pow,mul_one]
  conv => lhs; lhs; rw [← he]
  rw [sub_eq_add_neg,add_pow,mul_sum,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [show j+i*N-1=j-1+N*i by rw [mul_comm i];omega,pow_add,pow_mul]
  unfold bcoef m
  ring

theorem select_index {p N j a i : ℕ} (hn : 0 < N)
    (hi : i ≤ (p-1)/2) (h : j + i*N = p*a) :
    (coeff p N j a) = bcoef ((p-1)/2) i := by
  have h₁ : p*a-j = i*N := by omega
  have h₂ : N ∣ p*a-j := by rw [h₁]; exact dvd_mul_left _ _
  have h₃ : (p*a-j)/N = i := by rw [h₁,Nat.mul_div_cancel _ hn]
  simp [coeff,bcoef,h₂,h₃,hi,show j ≤ p*a by omega]

theorem zero_other {p N j a : ℕ}
    (h : ∀ i ≤ (p-1)/2, j+i*N ≠ p*a) : coeff p N j a = 0 := by
  unfold coeff
  dsimp only
  split
  next hc =>
    obtain ⟨hj,hd,ht⟩ := hc
    exact (h _ ht (by rw [Nat.div_mul_cancel hd];omega)).elim
  rfl

theorem index_small {p N j i : ℕ} (hn : N < p) (ho : Odd N) (hj : j < N) (hj' : 1 ≤ j)
    (hi : i ≤ (p-1)/2) (hd : p ∣ j+i*N) :
    1 ≤ (j+i*N)/p ∧ 2*((j+i*N)/p) < N := by
  have hp : 0 < p := by omega
  have h : 2*i+1 ≤ p := by omega
  have he := Nat.div_mul_cancel hd
  refine ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hd) hp,?_⟩
  obtain ⟨g,hg⟩ := ho
  by_contra! hu
  have hh := Nat.mul_le_mul_right p (show N+1 ≤ 2*((j+i*N)/p) by omega)
  nlinarith [Nat.mul_le_mul_right N h]

end MixedDerivatives
