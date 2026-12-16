module

public import MixedDerivatives.TaylorCut
public import MixedDerivatives.Coordinates

@[expose] public section
noncomputable section
namespace MixedDerivatives
open Finset


namespace Jet
open PowerSeries
variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R] {p : ℕ} {D : Derivation ℤ R R}
local notation "cf" => PowerSeries.coeff

variable {K : Type*} [Field K] [CharP K p]

theorem Smooth.transfer_boundary (s : Smooth p D) (r : Reduction R K p) (x : R) :
    c p (s.boundary x) = transfer r (r.map (s.top x)) := by
  obtain ⟨b,hb,hb'⟩ := final_block s.prime s.odd
  have ht : (b:R) * s.boundary x = (p:R)*s.top x := by
    apply mul_left_cancel₀ (pow_ne_zero (p-1) (Nat.cast_ne_zero.mpr s.prime.ne_zero : (p:R) ≠ 0))
    rw [← mul_assoc,← mul_assoc,← Nat.cast_pow,← Nat.cast_mul,← hb,
      boundary,s.coeff_low _ (by have := pow_pos s.prime.pos 2;omega),
      ← Function.iterate_succ_apply,Nat.cast_pow,← pow_succ, Nat.sub_add_cancel s.prime.pos,
      Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ p^2 from pow_pos s.prime.pos 2), s.eq_top]
  have h1 : (b:K) = 1 := by
    simpa only [map_natCast,map_one] using congrArg (ZMod.castHom (dvd_refl p) K) hb'
  have h2 : r.map (s.boundary x) = 0 := by
    have hh := congrArg r.map ht
    rwa [map_mul,map_mul,map_natCast,h1,one_mul,map_natCast,
      CharP.cast_eq_zero K p,zero_mul] at hh
  obtain ⟨v,hv⟩ := (r.kernel _).mp h2
  obtain ⟨w,hw⟩ := (r.kernel ((b:R)-1)).mp (by rw [map_sub,map_natCast,h1,map_one,sub_self])
  rw [transfer_map,← map_natCast (c (R:=R) p) p,← map_mul,← ht,
    ← sub_eq_zero, ← map_sub]
  apply c_zero
  refine ⟨-w*v, ?_⟩
  rw [hv]
  linear_combination -p*v*hw

theorem Smooth.pair (s : Smooth p D) (r : Reduction R K p) (a x : R) :
    read R s.prime (s.arc a * cut p (C (s.boundary x) * X^(p^2-1))) =
      transfer r (r.map a * r.map (s.top x)) := by
  rw [s.arc_apply,← map_mul,← mul_assoc, read_cut,coeff_mul_X_pow',
    ite_eq_left le_rfl,Nat.sub_self,coeff_mul_C,s.coeff_zero,map_mul,s.transfer_boundary r,
    transfer_map,← map_mul,transfer_map,map_mul]
  ring

theorem Smooth.trace (s : Smooth p D) (r : Reduction R K p) {ι : Type*} [Fintype ι]
    (x z : ι → R) (i : ℕ) (h : D (traceForm x z i (D ∘ x)) = 0) :
    read R s.prime (traceForm (s.arc ∘ x) (s.arc ∘ z) i (diff R p ∘ s.arc ∘ x)) =
      - transfer r (traceForm (r.map ∘ x) (r.map ∘ z) i (s.action r ∘ r.map ∘ x)) := by
  have hq : 0 < p^2-1 := by
    have := Nat.one_lt_pow (by decide : (2:ℕ) ≠ 0) s.prime.one_lt
    omega
  have ht : read R s.prime (s.arc (traceForm x z i (D ∘ x))) = 0 := by
    rw [s.arc_apply,s.constant_series h,read_cut,coeff_C,ite_eq_right hq.ne',map_zero]
  apply eq_neg_of_add_eq_zero_left
  rw [← ht]
  simp only [traceForm, Function.comp_apply, map_sum, s.action_map]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  rw [map_mul s.arc,s.velocity (x t),mul_add,map_add,s.pair r]
  simp only [map_mul s.arc,map_pow s.arc,map_mul r.map,map_pow r.map]
end Jet

end MixedDerivatives
