module

public import MockCoefficients.TaylorCycle

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Minors
open Finset Function
open scoped Classical

open PowerSeries
variable {R : Type} [CommRing R] {q : ℕ}

def rotate (R : Type) [CommRing R] (q : ℕ) : (PowerSeries (Cyclic R q))ˣ :=
  Units.map C.toMonoidHom (shift R q)

theorem rotate_order (R : Type) [CommRing R] (q : ℕ) :
    (rotate R q : PowerSeries (Cyclic R q))^q = 1 := by
  change C (shift R q : Cyclic R q) ^ q = 1
  rw [← map_pow,shift_order,map_one]

theorem tag_difference (q : ℕ) (f : PowerSeries R) :
    (rotate R q : PowerSeries (Cyclic R q))-1 ∣ tag q f - PowerSeries.map (neutral R q) f := by
  choose g hg using (fun n : ℕ => sub_one_dvd_pow_sub_one (shift R q : Cyclic R q) n)
  refine ⟨PowerSeries.mk (fun n => g n * neutral R q (coeff n f)),?_⟩
  change _ = (C (shift R q : Cyclic R q) - 1) * _
  rw [← map_one (C (R := Cyclic R q)),← map_sub]
  ext n
  rw [tag,RingHom.comp_apply,map_sub,coeff_rescale,coeff_map,coeff_C_mul,coeff_mk,
    ← mul_assoc,← hg,sub_mul,one_mul]

def displacement (q : ℕ) (v : (PowerSeries R)ˣ) : (PowerSeries (Cyclic R q))ˣ :=
  rotate R q * Units.map (tag q).toMonoidHom v *
    (Units.map (PowerSeries.map (neutral R q)).toMonoidHom v)⁻¹

theorem displacement_dvd (q : ℕ) (v : (PowerSeries R)ˣ) :
    (rotate R q : PowerSeries (Cyclic R q))-1 ∣
      (displacement q v : PowerSeries (Cyclic R q))-1 := by
  let a := (rotate R q : PowerSeries (Cyclic R q))
  let b := tag q (v : PowerSeries R)
  let c := Units.map (PowerSeries.map (neutral R q)).toMonoidHom v
  have hb : a-1 ∣ b-(c:PowerSeries (Cyclic R q)) := tag_difference q _
  change a-1 ∣ a*b*(c⁻¹ : (PowerSeries (Cyclic R q))ˣ).val - 1
  have he : a-1 ∣ a*b-c.val := by
    rw [show a*b-c.val = (a-1)*b+(b-c.val) by ring]
    exact dvd_add (dvd_mul_right ..) hb
  have hd := he.mul_right (c⁻¹).val
  rwa [sub_mul,Units.mul_inv] at hd

theorem displacement_moment (hq : q.Prime) (v : (PowerSeries R)ˣ) (n : ℕ) :
    (q : PowerSeries R)^(n/q) ∣ moment (project q) (displacement q v) n :=
  moment_dvd (project q) hq (rotate_order R q) (displacement_dvd q v) n

end Minors
end MockCoefficients
