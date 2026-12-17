module

public import MockCoefficients.ThetaEuler
public import MockCoefficients.TaylorReexpand

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace FrameSpan
open Finset Function
open scoped Classical

open Minors Monodromy PowerSeries
variable {K : Type} [Field K]

theorem euler_mul (f g : PowerSeries K) : euler (f*g) = euler f*g + f*euler g := by
  ext n
  simp only [euler,coeff_mk,coeff_mul,map_add,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro ij hij
  have hi := mem_antidiagonal.mp hij
  rw [← hi,Nat.cast_add]
  ring

theorem euler_sum {ι : Type} (s : Finset ι) (a : ι → PowerSeries K) :
    euler (∑ i ∈ s, a i) = ∑ i ∈ s, euler (a i) := by
  ext n
  simp only [euler,coeff_mk,map_sum,mul_sum]

theorem euler_const (c : K) : euler (C c) = 0 := by
  ext n
  by_cases hn : n = 0
  · simp [hn,euler]
  · simp [euler,coeff_C_of_ne_zero hn]

theorem euler_int (i : ℤ) : euler (i : PowerSeries K) = 0 := by
  simpa only [map_intCast] using (euler_const (i:K))

theorem euler_one (K : Type) [Field K] : euler (1 : PowerSeries K) = 0 := by
  simpa only [map_one] using (euler_const (1:K))

theorem euler_X (K : Type) [Field K] : euler (X : PowerSeries K) = X := by
  ext n
  by_cases hn : n = 1 <;> simp [euler,coeff_X,hn]

theorem euler_X_pow (K : Type) [Field K] (m : ℕ) :
    euler ((X:PowerSeries K)^m) = m * (X:PowerSeries K)^m := by
  induction m with
  | zero => simp [euler_one]
  | succ m ih =>
    rw [pow_succ,euler_mul,ih,euler_X,Nat.cast_succ]
    ring

theorem euler_zpow_step (v : (PowerSeries K)ˣ) (i : ℤ) :
    v.val * euler (v ^ (i+1)).val - (↑(i+1:ℤ):PowerSeries K) * (v ^ (i+1)).val * euler v.val =
      (v.val * euler (v^i).val - (i:PowerSeries K) * (v^i).val * euler v.val) * v.val := by
  rw [zpow_add,zpow_one,Units.val_mul,euler_mul,Int.cast_add,Int.cast_one]
  ring

theorem euler_zpow (v : (PowerSeries K)ˣ) (i : ℤ) :
    v.val * euler (v^i).val = (i:PowerSeries K) * (v^i).val * euler v.val := by
  rw [← sub_eq_zero]
  refine Int.induction_on i ?_ ?_ ?_
  · simp [euler_one]
  · intro n ih
    rw [euler_zpow_step,ih,zero_mul]
  · intro n ih
    apply (mul_eq_zero.mp (show _ * v.val = 0 from ?_)).resolve_right v.ne_zero
    rw [← euler_zpow_step,sub_add_cancel]
    exact ih

end FrameSpan
end MockCoefficients
