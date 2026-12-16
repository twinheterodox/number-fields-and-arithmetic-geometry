module

public import MixedDerivatives.TaylorProduct

@[expose] public section
noncomputable section
namespace MixedDerivatives
open Finset


namespace Jet
open PowerSeries
variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R] {p : ℕ} {D : Derivation ℤ R R}
local notation "cf" => PowerSeries.coeff

variable {K : Type*} [Field K]

theorem Smooth.top_add (s : Smooth p D) (x y : R) :
    s.top (x+y) = s.top x + s.top y := by
  apply mul_left_cancel₀ (pow_ne_zero p (Nat.cast_ne_zero.mpr s.prime.ne_zero : (p:R) ≠ 0))
  rw [mul_add,← s.eq_top,← s.eq_top,← s.eq_top]
  simpa only [pow_apply_eq_iterate] using!
    map_add ((D.toLinearMap : Module.End ℤ R)^(p^2)) x y

def Smooth.topAdd (s : Smooth p D) : R →+ R where
  toFun := s.top
  map_add' := s.top_add
  map_zero' := by simpa using s.top_add 0 0

def Smooth.lifted (s : Smooth p D) (r : Reduction R K p) :
    {g : K →+ K // ∀ a, g (r.map a) = r.map (s.top a)} := by
  refine descend r.map.toAddMonoidHom r.onto
    (r.map.toAddMonoidHom.comp s.topAdd) ?_
  intro a ha
  obtain ⟨b,rfl⟩ := (r.kernel a).mp ha
  change r.map (s.topAdd (p*b)) = 0
  rw [r.kernel,← nsmul_eq_mul,map_nsmul,nsmul_eq_mul]
  exact dvd_mul_right ..

def Smooth.action (s : Smooth p D) (r : Reduction R K p) : Derivation ℤ K K where
  toLinearMap := (s.lifted r).1.toIntLinearMap
  map_one_eq_zero' := by
    change (s.lifted r).1 1 = 0
    rw [← map_one r.map, (s.lifted r).2]
    have h : s.top 1 = 0 := by
      apply mul_left_cancel₀ (pow_ne_zero p (Nat.cast_ne_zero.mpr s.prime.ne_zero : (p:R) ≠ 0))
      rw [← s.eq_top,mul_zero]
      obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero 2 s.prime.ne_zero)
      rw [hn,Function.iterate_succ_apply,D.map_one_eq_zero,Function.iterate_fixed (map_zero D)]
    rw [h,map_zero]
  leibniz' x y := by
    obtain ⟨u,rfl⟩ := r.onto x
    obtain ⟨v,rfl⟩ := r.onto y
    let A := (s.lifted r).1
    change A (r.map u * r.map v) = r.map u * A (r.map v) + r.map v * A (r.map u)
    have h := (r.kernel _).mpr (s.top_rule u v)
    simp only [map_sub,map_add,map_mul,sub_eq_zero] at h
    unfold A
    rw [← map_mul, (s.lifted r).2, (s.lifted r).2, (s.lifted r).2,h]
    ring

theorem Smooth.action_map (s : Smooth p D) (r : Reduction R K p) (a : R) :
    s.action r (r.map a) = r.map (s.top a) := (s.lifted r).2 a
end Jet

end MixedDerivatives
