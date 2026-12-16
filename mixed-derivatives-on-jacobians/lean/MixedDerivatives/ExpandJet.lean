module

public import MixedDerivatives.Thick

@[expose] public section
noncomputable section
namespace MixedDerivatives
open Finset

namespace Jet
open PowerSeries
variable {R K : Type*} [CommRing R] [Field K] {p : ℕ}
local notation "cf" => PowerSeries.coeff

variable (hp : p.Prime) (φ : R →+* Thick R p)

def changeBase : R⟦X⟧ →+* S R p where
  toFun x := cut p (expand p hp.ne_zero (liftSeries (PowerSeries.map φ x)))
  map_zero' := by
    rw [← map_zero (cut (R:=R) p)]
    apply cut_red
    rw [map_expand,reduce_lift,map_zero,map_zero,map_zero]
  map_one' := by
    rw [← map_one (cut (R:=R) p)]
    apply cut_red
    rw [map_expand,reduce_lift,map_one,map_one,map_one]
  map_mul' x y := by
    rw [← map_mul (cut (R:=R) p)]
    apply cut_red
    simp only [map_mul,map_expand,reduce_lift]
  map_add' x y := by
    rw [← map_add (cut (R:=R) p)]
    apply cut_red
    simp only [map_add,map_expand,reduce_lift]

theorem change_apply (x : R⟦X⟧) : changeBase hp φ x =
    cut p (expand p hp.ne_zero (liftSeries (PowerSeries.map φ x))) := rfl

theorem change_X : changeBase hp φ X = cut p (X^p) := by
  rw [change_apply]
  apply cut_red
  rw [map_expand,reduce_lift,map_pow,PowerSeries.map_X,PowerSeries.map_X,expand_X]

def stretched : S R p →+* S R p :=
  Ideal.Quotient.lift _ (changeBase hp φ) (by
    intro v hv
    have hh : cut p v = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hv
    obtain ⟨a,b,rfl⟩ := (vanish _).mp hh
    have hz := high_zero R p
    rw [map_pow] at hz
    rw [map_add,map_mul,map_mul,map_pow C,map_natCast C,map_pow,map_natCast,
      square_zero,mul_zero,zero_add,map_pow,change_X,map_pow,← pow_mul,
      mul_comm p (p^2),pow_mul,hz,zero_pow hp.ne_zero,mul_zero])

theorem stretch_cut (x : R⟦X⟧) :
    stretched hp φ (cut p x) = changeBase hp φ x := rfl

theorem lift_congr [CharP K p] (r : Reduction R K p)
    (hφ : ∀ a, down r (φ a) = r.map a ^ p) (x : R⟦X⟧) :
    ∃ v : R⟦X⟧, x^p = expand p hp.ne_zero (liftSeries (PowerSeries.map φ x)) + p*v := by
  let : Fact p.Prime := ⟨hp⟩
  let u := liftSeries (PowerSeries.map φ x)
  have hu : PowerSeries.map r.map u = PowerSeries.map (frobenius K p)
      (PowerSeries.map r.map x) := by
    have he := reduce_lift (PowerSeries.map φ x)
    ext i
    simp only [coeff_map,frobenius_def]
    rw [← down_red r,← coeff_map,show PowerSeries.map (red p) u = _ from he,coeff_map,hφ]
  have h (i : ℕ) : (p:R) ∣ cf i (x^p-expand p hp.ne_zero u) := by
    rw [← r.kernel,← coeff_map,map_sub,map_pow,map_expand,hu,
      ← map_expand,map_frobenius_expand,sub_self,map_zero]
  choose b hb using h
  refine ⟨PowerSeries.mk b, sub_eq_iff_eq_add'.mp ?_⟩
  change x^p - expand p hp.ne_zero u = _
  rw [← map_natCast (C (R:=R)) p]
  ext i
  rw [coeff_C_mul,coeff_mk,hb]
end Jet
end MixedDerivatives
