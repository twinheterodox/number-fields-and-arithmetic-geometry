module

public import OnoSums.Scale
public import OnoSums.Divisor

@[expose] public section
noncomputable section
namespace OnoSums

open Finset Real
variable {N j a b : ℕ}

def unitWeight (N a b j : ℕ) := kloosterman .modified (N*a) (N*b) (N*j) /
  ((j:ℝ)*N.totient)

theorem unit_le (a b : ℕ) (hN : 0 < N) (hj : 0 < j) :
    |unitWeight N a b j| ≤ 1 := by
  have hφ := Nat.totient_pos.mpr hN
  rw [unitWeight,abs_div,abs_of_pos (by positivity : 0 < (j:ℝ)*N.totient),
    div_le_iff₀ (by positivity),one_mul]
  exact (trivial_bound .modified _ _ (Nat.mul_pos hN hj)).trans (by exact_mod_cast phi_bound N j)

theorem unit_reduce (a b : ℕ) (hN : 0 < N) (hj : 0 < j) :
    |unitWeight N a b j| ≤ |kloosterman .modified a b j| / (j.totient : ℝ) := by
  let : NeZero N := ⟨hN.ne'⟩
  let : NeZero j := ⟨hj.ne'⟩
  have hφ := Nat.totient_pos.mpr hN
  have hψ := Nat.totient_pos.mpr hj
  have hs := congrArg abs (kloosterman_scale (N:=N) (j:=j) a b)
  rw [abs_mul,abs_mul,Nat.abs_cast,Nat.abs_cast] at hs
  rw [unitWeight,abs_div,abs_of_pos (by positivity : 0 < (j:ℝ)*N.totient)]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [mul_comm _ (j.totient : ℝ),hs,mul_comm |kloosterman .modified a b j|]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast phi_bound N j) (abs_nonneg _)

theorem phi_divisors (hj : 0 < j) : (j:ℝ) / j.totient ≤ j.divisors.card := by
  have hφ := Nat.totient_pos.mpr hj
  apply (div_le_iff₀ (by positivity)).mpr
  have h : ∑ i ∈ j.divisors, i.totient ≤ ∑ _ ∈ j.divisors, j.totient :=
    sum_le_sum fun _ hi => Nat.le_of_dvd hφ (Nat.totient_dvd_of_dvd (Nat.mem_divisors.mp hi).1)
  rw [Nat.sum_totient,sum_const,smul_eq_mul] at h
  exact_mod_cast h

theorem linear_weight (hw : Weil) (hN : 0 < N) (ha : 0 < a) (hb : 0 < b) (hj : 0 < j) :
    |unitWeight N a b j| / j ≤ √(Nat.gcd a b : ℝ) * divisorTerm j := by
  have hψ := Nat.totient_pos.mpr hj
  have hg : ((Nat.gcd (Nat.gcd a b) j : ℕ):ℝ) ≤ (Nat.gcd a b : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_left b ha)
      (Nat.gcd_dvd_left (Nat.gcd a b) j)
  have hk : |kloosterman .modified a b j| ≤
      (j.divisors.card : ℝ) * (√(j:ℝ)*√(Nat.gcd a b : ℝ)) := by
    apply (hw a b j ha hb hj).trans
    rw [Real.sqrt_mul (Nat.cast_nonneg j)]
    gcongr
  calc
    _ ≤ |kloosterman .modified a b j| / j.totient / j := by
      gcongr
      exact unit_reduce a b hN hj
    _ ≤ (j.divisors.card : ℝ) * (√(j:ℝ)*√(Nat.gcd a b : ℝ)) / j.totient / j := by gcongr
    _ = (j:ℝ) / j.totient * (j.divisors.card * (√(Nat.gcd a b : ℝ) * z j)) := by
      unfold z
      field_simp
      rw [Real.sq_sqrt (by positivity)]
    _ ≤ (j.divisors.card:ℝ) * (j.divisors.card * (√(Nat.gcd a b : ℝ) * z j)) :=
      mul_le_mul_of_nonneg_right (phi_divisors hj)
        (mul_nonneg (by positivity) (mul_nonneg (by positivity) (z_nn j)))
    _ = _ := by unfold divisorTerm; ring

end OnoSums
