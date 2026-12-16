module

public import MixedDerivatives.JetRead
public import MixedDerivatives.OtherWeights

@[expose] public section
noncomputable section
namespace MixedDerivatives
open Finset


namespace Jet
open PowerSeries
variable {R K : Type*} [CommRing R] [Field K] {p : ℕ}
local notation "cf" => PowerSeries.coeff

theorem map_deriv {A : Type*} [CommRing A] (f : R →+* A) (x : R⟦X⟧) :
    PowerSeries.map f (d⁄dX x) = d⁄dX (PowerSeries.map f x) := by
  ext i
  simp [coeff_map,coeff_derivative]

theorem actual (r : Reduction R K p) (hp : p.Prime) [CharP K p] :
    Moment p (diff R p) (read R hp) (transfer r) (eval r hp) := by
  refine ⟨square_zero R p,read_diff hp,?_⟩
  intro u v e he
  obtain ⟨x,rfl⟩ := onto R p u
  obtain ⟨z,rfl⟩ := onto R p v
  rw [diff_cut,← map_pow,← map_pow (cut (R:=R) p),← map_mul,← map_mul,
    ← nsmul_eq_mul,map_nsmul,nsmul_eq_mul,read_cut,← transfer_map r,
    ← coeff_map]
  simp only [map_mul,map_pow,map_deriv]
  rw [Arc.select₂ hp _ _ _ he,eval_cut,eval_cut,eval_cut]
  split
  · simp only [← coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_derivative,
      Nat.cast_zero,zero_add,mul_one]
  rw [map_zero]

theorem transfer_inj [IsDomain R] [CharZero R] (r : Reduction R K p) (hp : p.Prime) :
    Function.Injective (transfer r) := by
  intro x y he
  obtain ⟨a,rfl⟩ := r.onto x
  obtain ⟨b,rfl⟩ := r.onto y
  rw [transfer_map,transfer_map,← sub_eq_zero,← mul_sub,← map_sub,
    ← map_natCast (c (R:=R) p) p,← map_mul] at he
  have h : (p:R)^2 ∣ (p:R)*(a-b) := by
    simpa using dropped (x := C ((p:R)*(a-b))) he (pow_pos hp.pos 2)
  rw [sq,mul_dvd_mul_iff_left (Nat.cast_ne_zero.mpr hp.ne_zero : (p:R) ≠ 0)] at h
  exact sub_eq_zero.mp (by rw [← map_sub, r.kernel]; exact h)
end Jet

end MixedDerivatives
