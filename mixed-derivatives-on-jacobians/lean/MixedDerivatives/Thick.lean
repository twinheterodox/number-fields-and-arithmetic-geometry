module

public import MixedDerivatives.Boundary

@[expose] public section
noncomputable section
namespace MixedDerivatives
open Finset

namespace Jet
open PowerSeries
variable {R K : Type*} [CommRing R] [Field K] {p : ℕ}
local notation "cf" => PowerSeries.coeff

abbrev Thick (R : Type*) [CommRing R] (p : ℕ) := R ⧸ Ideal.span {(p:R)^2}

def red (p : ℕ) : R →+* Thick R p := Ideal.Quotient.mk _

theorem red_zero (x : R) : red p x = 0 ↔ (p:R)^2 ∣ x := by
  rw [red,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]

def down (r : Reduction R K p) : Thick R p →+* K :=
  Ideal.Quotient.lift _ r.map (fun a h => (r.kernel a).mpr
    ((dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans (Ideal.mem_span_singleton.mp h)))

theorem down_red (r : Reduction R K p) (a : R) : down r (red p a) = r.map a := rfl

def liftSeries (x : (Thick R p)⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun i => Function.surjInv
    (show Function.Surjective (red (R:=R) p) from Ideal.Quotient.mk_surjective) (cf i x)

theorem reduce_lift (x : (Thick R p)⟦X⟧) :
    PowerSeries.map (red p) (liftSeries x) = x := by
  ext i
  rw [coeff_map,liftSeries,coeff_mk]
  exact Function.rightInverse_surjInv _ _

theorem cut_red {x y : R⟦X⟧}
    (h : PowerSeries.map (red p) x = PowerSeries.map (red p) y) : cut p x = cut p y := by
  have hd (i : ℕ) : (p:R)^2 ∣ cf i (x-y) := by
    rw [← red_zero,← coeff_map,map_sub,h,sub_self,map_zero]
  choose b hb using hd
  rw [← sub_eq_zero,← map_sub,vanish]
  refine ⟨PowerSeries.mk b,0,?_⟩
  rw [zero_mul,add_zero]
  ext i
  rw [coeff_mul_C,coeff_mk,hb,mul_comm]
end Jet
end MixedDerivatives
