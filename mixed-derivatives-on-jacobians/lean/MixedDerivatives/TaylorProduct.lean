module

public import MixedDerivatives.IntegralJet
public import MixedDerivatives.JetMoment

@[expose] public section
noncomputable section
namespace MixedDerivatives
open Finset


namespace Jet
open PowerSeries
variable {R : Type*} [CommRing R] {p : ℕ} {D : Derivation ℤ R R}
local notation "cf" => PowerSeries.coeff

theorem Smooth.coeff_zero (s : Smooth p D) (x : R) : cf 0 (s.taylor x) = x := by
  simpa using s.coeff_low x (pow_pos s.prime.pos 2)

theorem Smooth.const (s : Smooth p D) (x : R) : constantCoeff (s.taylor x) = x := by
  rw [← coeff_zero_eq_constantCoeff_apply,s.coeff_zero]

theorem Smooth.term (s : Smooth p D) (x y : R) (k i : ℕ)
    (hi : i ≤ k) (h₁ : i < p^2) (h₂ : k-i < p^2) :
    k.choose i • (D^[i] x * D^[k-i] y) =
      (k.factorial:R) * (cf i (s.taylor x) * cf (k-i) (s.taylor y)) := by
  rw [nsmul_eq_mul, ← s.coeff_low x h₁,← s.coeff_low y h₂]
  have h := congrArg (fun n : ℕ => (n:R)) (Nat.choose_mul_factorial_mul_factorial hi)
  simp only [Nat.cast_mul] at h
  rw [← h]
  ring

theorem Smooth.coeff_prod [IsDomain R] [CharZero R] (s : Smooth p D) (x y : R) (k : ℕ) (hk : k < p^2) :
    cf k (s.taylor (x*y)) = cf k (s.taylor x * s.taylor y) := by
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k) : (k.factorial:R) ≠ 0)
  rw [s.coeff_low _ hk, product_range,coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => cf i (s.taylor x) * cf j (s.taylor y)),
    mul_sum]
  apply sum_congr rfl
  intro i hi
  have hu := Nat.le_of_lt_succ (mem_range.mp hi)
  exact s.term x y k i hu (by omega) (by omega)

theorem Smooth.defect (s : Smooth p D) (x y : R) :
    D^[p^2] (x*y) =
      D^[p^2] x * y + x * D^[p^2] y +
        ((p^2).factorial:R) * cf (p^2) (s.taylor x * s.taylor y) := by
  let q := p^2
  have hq : 0 < q := pow_pos s.prime.pos 2
  have h (i : ℕ) (hi : i ∈ range (q+1)) :
      q.choose i • (D^[i] x * D^[q-i] y) =
        ((if i=q then D^[q] x*y else 0) + (if i=0 then x*D^[q] y else 0)) +
        q.factorial * (cf i (s.taylor x) * cf (q-i) (s.taylor y)) := by
    by_cases h0 : i=0
    · subst i
      simp [Ne.symm hq.ne',s.coeff_high y (le_refl q)]
    by_cases h₁ : i=q
    · subst i
      simp [hq.ne',s.coeff_high x (le_refl q)]
    have h' := mem_range.mp hi
    rw [ite_eq_right h0,ite_eq_right h₁, zero_add,zero_add]
    exact s.term x y q i (by omega) (by change i < q;omega) (by change q-i < q; omega)
  rw [product_range, sum_congr rfl h,sum_add_distrib,sum_add_distrib,← mul_sum,coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => cf i (s.taylor x) * cf j (s.taylor y))]
  simp [q]

theorem Smooth.top_rule [IsDomain R] [CharZero R] (s : Smooth p D) (x y : R) :
    (p:R) ∣ s.top (x*y) - (s.top x*y + x*s.top y) := by
  obtain ⟨b,hb,_⟩ := final_block s.prime s.odd
  have hfac : (p^2).factorial = p^p * (p*b) := by
    have hh : p^2*(p^2-1).factorial = (p^2).factorial := by
      conv => lhs; lhs; rw [← Nat.sub_add_cancel (pow_pos s.prime.pos 2)]
      rw [← Nat.factorial_succ, Nat.sub_add_cancel (pow_pos s.prime.pos 2)]
    rw [← hh,hb]
    have he : p^(p-1)*p=p^p := by rw [← pow_succ,Nat.sub_add_cancel s.prime.pos]
    rw [← he]
    ring
  have he := s.defect x y
  simp only [s.eq_top,hfac,Nat.cast_mul, Nat.cast_pow] at he
  refine ⟨(b:R)*cf (p^2) (s.taylor x * s.taylor y),?_⟩
  apply mul_left_cancel₀ (pow_ne_zero p (Nat.cast_ne_zero.mpr s.prime.ne_zero : (p:R) ≠ 0))
  linear_combination he
end Jet

end MixedDerivatives
