module

public import MockCoefficients.FrameCharacters
public import MockCoefficients.FrameTheta

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace FrameSpan
open Finset Function
open scoped Classical

open Minors Monodromy PowerSeries
variable {R : Type} [CommRing R] {q : ℕ} [NeZero q]

def moved (q j : ℕ) := rescale (Projection.root q ^ j)

theorem eval_tag (ρ : R →+* ℂ) (q : ℕ) [NeZero q] (j : ℕ) (f : PowerSeries R) :
    PowerSeries.map (evaluate ρ q j) (Minors.tag q f) = moved q j (PowerSeries.map ρ f) := by
  ext n
  rw [moved,coeff_map,Minors.tag,RingHom.comp_apply,coeff_rescale,map_mul,map_pow,eval_shift,
    coeff_map,eval_neutral,coeff_rescale,coeff_map]

theorem eval_base (ρ : R →+* ℂ) (q : ℕ) [NeZero q] (j : ℕ) (f : PowerSeries R) :
    PowerSeries.map (evaluate ρ q j) (PowerSeries.map (neutral R q) f) =
      PowerSeries.map ρ f := by
  ext n
  rw [coeff_map,coeff_map,eval_neutral,coeff_map]

def chord (ρ : R →+* ℂ) (v : (PowerSeries R)ˣ) (q : ℕ) [NeZero q] (j : ℕ) :=
  PowerSeries.map (evaluate ρ q j) (displacement q v).val

theorem displacement_base (v : (PowerSeries R)ˣ) (q : ℕ) :
    (displacement q v).val * PowerSeries.map (neutral R q) v.val =
      C (shift R q).val * Minors.tag q v.val := by
  let u := Units.map (PowerSeries.map (neutral R q)).toMonoidHom v
  change ((rotate R q * Units.map (Minors.tag q).toMonoidHom v * u⁻¹) * u).val = _
  rw [inv_mul_cancel_right]
  rfl

theorem chord_base (ρ : R →+* ℂ) (v : (PowerSeries R)ˣ) (q : ℕ) [NeZero q] (j : ℕ) :
    chord ρ v q j * (send ρ v).val =
      C (Projection.root q ^ j) * moved q j (send ρ v).val := by
  have he := congrArg (PowerSeries.map (evaluate ρ q j)) (displacement_base v q)
  rw [map_mul,map_mul,map_C,eval_shift,eval_base,eval_tag] at he
  exact he

theorem chord_eq {ρ : R →+* ℂ} {v : (PowerSeries R)ˣ}
    (hv : X * (send ρ v).val * P = Q) (q : ℕ) [NeZero q] (j : ℕ) :
    chord ρ v q j * Q * moved q j P = moved q j Q * P := by
  have hx : moved q j X = C (Projection.root q ^ j) * X := rescale_X _
  rw [← hv,map_mul,map_mul,hx]
  linear_combination X * P * moved q j P * chord_base ρ v q j

end FrameSpan
end MockCoefficients
