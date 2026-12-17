module

public import MockCoefficients.TaylorDisplacement

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Minors
open Finset Function
open scoped Classical

open PowerSeries
variable {R : Type} [CommRing R] {q : ℕ}

theorem project_scale (f : PowerSeries R) (g : PowerSeries (Cyclic R q)) :
    project q (PowerSeries.map (neutral R q) f * g) = f * project q g := by
  ext n
  rw [project_coeff,coeff_mul,coeff_mul,AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [coeff_map,project_coeff]
  exact AddMonoidAlgebra.coeff_single_zero_mul _ _ _

theorem inverse_shift (R : Type) [CommRing R] (q h : ℕ) :
    (((shift R q)⁻¹).val)^h = AddMonoidAlgebra.single (-(h : ZMod q)) (1:R) := by
  change (AddMonoidAlgebra.single (-1 : ZMod q) (1:R))^h = _
  rw [AddMonoidAlgebra.single_pow,nsmul_eq_mul,mul_neg_one,one_pow]

def polarTag (q h : ℕ) (f : PowerSeries R) :=
  ((rotate R q)⁻¹).val ^ h * tag q f

theorem polar_coeff (q h : ℕ) (f : PowerSeries R) (n : ℕ) :
    coeff n (polarTag q h f) =
      AddMonoidAlgebra.single ((n:ZMod q) - h) (coeff n f) := by
  change coeff n ((C (((shift R q)⁻¹).val))^h * tag q f) = _
  rw [← map_pow,inverse_shift,coeff_C_mul,tag_coeff,AddMonoidAlgebra.single_mul_single,
    one_mul,add_comm,sub_eq_add_neg]

def removed (q h : ℕ) (f : PowerSeries R) := f - project q (polarTag q h f)

theorem removed_coeff (q h : ℕ) (f : PowerSeries R) (n : ℕ) :
    coeff n (removed q h f) = if n ≡ h [MOD q] then 0 else coeff n f := by
  rw [removed,map_sub,project_coeff,polar_coeff,AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
  simp only [sub_eq_zero,ZMod.natCast_eq_natCast_iff]
  split <;> simp_all

end Minors
end MockCoefficients
