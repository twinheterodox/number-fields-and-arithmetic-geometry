module

public import MixedDerivatives.Moment
public import Mathlib.RingTheory.Ideal.Quotient.Basic

@[expose] public section
noncomputable section
namespace MixedDerivatives
open Finset


namespace Jet
open PowerSeries
variable {R K : Type*} [CommRing R] [Field K] {p : ℕ}
local notation "cf" => PowerSeries.coeff

def truncIdeal (R : Type*) [CommRing R] (p : ℕ) : Ideal R⟦X⟧ :=
  Ideal.span {C ((p:R)^2), X^(p^2)}

abbrev S (R : Type*) [CommRing R] (p : ℕ) := R⟦X⟧ ⧸ truncIdeal R p

def cut (p : ℕ) : R⟦X⟧ →+* S R p := Ideal.Quotient.mk _

def c (p : ℕ) : R →+* S R p := (cut p).comp C

theorem onto (R : Type*) [CommRing R] (p : ℕ) : Function.Surjective (cut (R:=R) p) :=
  Ideal.Quotient.mk_surjective

theorem vanish (v : R⟦X⟧) : cut p v = 0 ↔
    ∃ a b : R⟦X⟧, a * C ((p:R)^2) + b * X^(p^2) = v := by
  rw [cut,Ideal.Quotient.eq_zero_iff_mem,truncIdeal,Ideal.mem_span_pair]

theorem square_zero (R : Type*) [CommRing R] (p : ℕ) : (p:S R p)^2 = 0 := by
  rw [← map_natCast (cut (R:=R) p) p, ← map_pow,vanish]
  exact ⟨1,0,by simp⟩

theorem high_zero (R : Type*) [CommRing R] (p : ℕ) :
    cut p (X^(p^2) : R⟦X⟧) = 0 := (vanish _).mpr ⟨0,1,by simp⟩

theorem dropped {x : R⟦X⟧} (hx : cut p x = 0) {k : ℕ} (hk : k < p^2) :
    (p:R)^2 ∣ cf k x := by
  obtain ⟨a,b,rfl⟩ := (vanish _).mp hx
  have hh : cf k (b * X^(p^2)) = 0 :=
    X_pow_dvd_iff.mp (dvd_mul_left _ b) k hk
  rw [map_add,hh,add_zero,coeff_mul_C]
  exact dvd_mul_left ..

theorem compatible (p : ℕ) (x : R⟦X⟧) (hx : cut p x = 0) :
    cut p (d⁄dX x) = 0 := by
  obtain ⟨a,b,rfl⟩ := (vanish _).mp hx
  have h := high_zero R p
  rw [map_pow] at h
  rw [map_add,Derivation.leibniz,Derivation.leibniz,derivative_C,derivative_X_pow]
  simp [smul_eq_mul,Nat.cast_pow,square_zero,h]

local instance intS (R : Type*) [CommRing R] (p : ℕ) : Algebra ℤ (S R p) :=
  Ring.toIntAlgebra _

def diff (R : Type*) [CommRing R] (p : ℕ) : Derivation ℤ (S R p) (S R p) :=
  (Derivation.liftOfSurjective (Ideal.Quotient.mkₐ_surjective R (truncIdeal R p))
    (d := derivative) (compatible p)).restrictScalars ℤ

theorem diff_cut (x : R⟦X⟧) : diff R p (cut p x) = cut p (d⁄dX x) :=
  Derivation.liftOfSurjective_apply (Ideal.Quotient.mkₐ_surjective R (truncIdeal R p))
    (d := derivative) (compatible p) x

theorem c_zero {v : R} (h : (p:R)^2 ∣ v) : c p v = 0 := by
  obtain ⟨a,rfl⟩ := h
  rw [map_mul,map_pow,map_natCast,square_zero,zero_mul]
end Jet

end MixedDerivatives
