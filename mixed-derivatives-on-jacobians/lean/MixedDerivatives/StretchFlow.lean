module

public import MixedDerivatives.ExpandJet

@[expose] public section
noncomputable section
namespace MixedDerivatives
open Finset

namespace Jet
open PowerSeries
variable {R K : Type*} [CommRing R] [Field K] {p : ℕ}
local notation "cf" => PowerSeries.coeff

variable (hp : p.Prime) (φ : R →+* Thick R p)

theorem shifted (u : R⟦X⟧) :
    d⁄dX (expand p hp.ne_zero u) = (p:R⟦X⟧) * (X^(p-1) * expand p hp.ne_zero (d⁄dX u)) := by
  rw [expand_apply,expand_apply,derivative_subst (HasSubst.X_pow hp.ne_zero),
    derivative_X_pow,map_natCast]
  ring

theorem speed (u : R⟦X⟧) :
    cut p (X^(p-1) * expand p hp.ne_zero (d⁄dX (liftSeries (PowerSeries.map φ u)))) =
      cut p (X^(p-1)) * changeBase hp φ (d⁄dX u) := by
  rw [change_apply,← map_mul]
  apply cut_red
  simp only [map_mul,map_expand,map_deriv,reduce_lift]

theorem variation (u : R⟦X⟧) :
    diff R p (stretched hp φ (cut p u)) =
      (p:S R p) * (cut p (X^(p-1)) * changeBase hp φ (d⁄dX u)) := by
  rw [stretch_cut,change_apply,diff_cut,shifted hp,map_mul,map_natCast,speed hp φ]

theorem tangent [IsDomain R] [CharZero R] [CharP K p] (r : Reduction R K p)
    (hφ : ∀ a, down r (φ a) = r.map a ^ p) (u : R⟦X⟧) :
    ∃ H : S R p, cut p u ^ p = stretched hp φ (cut p u) + p*H ∧
      cut p u ^ (p-1) * diff R p (cut p u) =
        cut p (X^(p-1)) * changeBase hp φ (d⁄dX u) + diff R p H := by
  obtain ⟨v,hv⟩ := lift_congr hp φ r hφ u
  refine ⟨cut p v,?_,?_⟩
  · rw [stretch_cut,change_apply,← map_pow,hv,map_add,map_mul,map_natCast]
  have hh := congrArg (PowerSeries.derivative (R:=R)) hv
  rw [Derivation.leibniz_pow,nsmul_eq_mul,smul_eq_mul,map_add,shifted hp,
    Derivation.leibniz,Derivation.map_natCast,smul_zero,add_zero,smul_eq_mul,
    ← mul_add] at hh
  have hn : (p:R⟦X⟧) ≠ 0 := by
    intro ee
    have ej := congrArg (constantCoeff (R:=R)) ee
    rw [map_natCast,map_zero] at ej
    exact Nat.cast_ne_zero.mpr hp.ne_zero ej
  have he := mul_left_cancel₀ hn hh
  rw [diff_cut,diff_cut,← map_pow,← map_mul,he,map_add,speed hp φ]

variable [IsDomain R] [CharZero R] {D : Derivation ℤ R R}

theorem Smooth.change_motion (s : Smooth p D) (x : R) :
    changeBase s.prime φ (d⁄dX (s.taylor x)) = stretched s.prime φ (s.arc (D x)) := by
  rw [s.arc_apply,stretch_cut,change_apply,change_apply]
  have h : ∀ k < p^2, cf k (expand p s.prime.ne_zero (PowerSeries.map φ (d⁄dX (s.taylor x)))) =
      cf k (expand p s.prime.ne_zero (PowerSeries.map φ (s.taylor (D x)))) := by
    intro k hk
    rw [coeff_expand,coeff_expand,coeff_map,coeff_map,
      s.motion _ _ (by
        have h1 := (Nat.div_lt_iff_lt_mul s.prime.pos).mpr (show k < p*p by simpa [sq] using hk)
        have h2 : p < p^2 := by rw [sq]; exact lt_mul_of_one_lt_right s.prime.pos s.prime.one_lt
        omega)]
  rw [← sub_eq_zero,← map_sub]
  let f := expand p s.prime.ne_zero (liftSeries (PowerSeries.map φ (d⁄dX (s.taylor x)))) -
    expand p s.prime.ne_zero (liftSeries (PowerSeries.map φ (s.taylor (D x))))
  have hd : X^(p^2) ∣ PowerSeries.map (red p) f := by
    simp only [f,map_sub,map_expand,reduce_lift]
    exact X_pow_dvd_iff.mpr fun i hi => by rw [map_sub,h i hi,sub_self]
  obtain ⟨v,hv⟩ := hd
  have eq : cut p f = cut p (X^(p^2) * liftSeries v) :=
    cut_red (by rw [hv,map_mul,map_pow,PowerSeries.map_X,reduce_lift])
  rw [map_mul,high_zero,zero_mul] at eq
  exact eq
end Jet
end MixedDerivatives
