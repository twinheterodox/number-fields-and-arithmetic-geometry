module

public import MockCoefficients.TaylorInteger

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Minors
open Finset Function
open scoped Classical

variable {A B ι : Type} [CommRing A] [CommRing B] {q e : ℕ} {x : B}

def moment (p : B →+ A) (u : Bˣ) (n : ℕ) : A :=
  p (((u:B)-1)^n)

theorem project_power (p : B →+ A) {y : B} (h : (q:B)^e ∣ y) : (q:A)^e ∣ p y := by
  obtain ⟨b,rfl⟩ := h
  refine ⟨p b,?_⟩
  rw [← Nat.cast_pow,← nsmul_eq_mul,map_nsmul,nsmul_eq_mul,Nat.cast_pow]

theorem moment_dvd (p : B →+ A) (hq : q.Prime) (hx : x^q = 1)
    {u : Bˣ} (hy : x-1 ∣ (u:B)-1) (n : ℕ) :
    (q:A)^(n/q) ∣ moment p u n :=
  project_power p (cycle_remainder hq hx hy (Nat.mul_div_le n q))

theorem projected_expansion (p : B →+ A) (hp : p 1 = 1) (u : Bˣ) (i : ℤ) (N : ℕ) :
    p (expansion i ((u:B)-1) (N+1)) =
      (∑ n ∈ range N, ((Ring.choose i (n+1) : ℤ) : A) * moment p u (n+1)) + 1 := by
  simp only [expansion,sum_range_succ',map_add,map_sum,Ring.choose_zero_right,
    Int.cast_one,pow_zero,one_mul,hp]
  congr 1
  refine sum_congr rfl fun n _ => ?_
  rw [← zsmul_eq_mul,map_zsmul,zsmul_eq_mul,moment]

theorem projected_remainder (p : B →+ A) (hp : p 1 = 1) (hq : q.Prime) (hx : x^q = 1)
    {u : Bˣ} (hy : x-1 ∣ (u:B)-1) (i : ℤ) {N : ℕ} (hn : q*e ≤ N+1) :
    (q:A)^e ∣ 1 - p ((u ^ i : Bˣ) : B) +
      ∑ n ∈ range N, ((Ring.choose i (n+1) : ℤ) : A) * moment p u (n+1) := by
  have hd := project_power p (cycle_expansion hq hx u hy i hn)
  rw [map_sub,projected_expansion p hp] at hd
  rw [sub_add_eq_add_sub,add_comm]
  exact dvd_sub_comm.mp hd

def sample (s : Finset ι) (a : ι → A) (k : ι → ℤ) (n : ℕ) : A :=
  ∑ i ∈ s, a i * ((Ring.choose (k i) n : ℤ) : A)

theorem sample_expansion (p : B →+ A) (hp : p 1 = 1) (hq : q.Prime) (hx : x^q = 1)
    {u : Bˣ} (hy : x-1 ∣ (u:B)-1) {N : ℕ} (hn : q*e ≤ N+1)
    (s : Finset ι) (a : ι → A) (k : ι → ℤ) :
    (q:A)^e ∣ (∑ i ∈ s, a i * (1 - p ((u ^ k i : Bˣ) : B))) +
      ∑ n ∈ range N, sample s a k (n+1) * moment p u (n+1) := by
  simp only [sample,sum_mul,mul_assoc]
  rw [sum_comm (s := range N),← sum_add_distrib]
  apply Finset.dvd_sum
  intro i _
  rw [← mul_sum,← mul_add]
  exact (projected_remainder p hp hq hx hy (k i) hn).mul_left _

end Minors
end MockCoefficients
