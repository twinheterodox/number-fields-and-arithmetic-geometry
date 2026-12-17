module

public import MockCoefficients.TaylorTotal
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Minors
open Finset Function
open scoped Classical

open PowerSeries
variable {R : Type} [CommRing R] {q : ℕ}

abbrev Cyclic (R : Type) [CommRing R] (q : ℕ) := AddMonoidAlgebra R (ZMod q)

def shift (R : Type) [CommRing R] (q : ℕ) : (Cyclic R q)ˣ where
  val := .single 1 1
  inv := .single (-1) 1
  val_inv := by rw [AddMonoidAlgebra.single_mul_single,add_neg_cancel,one_mul]; rfl
  inv_val := by rw [AddMonoidAlgebra.single_mul_single,neg_add_cancel,one_mul]; rfl

theorem shift_pow (R : Type) [CommRing R] (q n : ℕ) :
    (shift R q : Cyclic R q)^n = .single (n : ZMod q) 1 := by
  change (AddMonoidAlgebra.single (1 : ZMod q) (1:R))^n = _
  rw [AddMonoidAlgebra.single_pow,nsmul_eq_mul,mul_one,one_pow]

theorem shift_order (R : Type) [CommRing R] (q : ℕ) :
    (shift R q : Cyclic R q)^q = 1 := by
  rw [shift_pow,ZMod.natCast_self]
  rfl

def neutral (R : Type) [CommRing R] (q : ℕ) : R →+* Cyclic R q :=
  AddMonoidAlgebra.singleZeroRingHom

def tag (q : ℕ) : PowerSeries R →+* PowerSeries (Cyclic R q) :=
  (rescale (shift R q : Cyclic R q)).comp (PowerSeries.map (neutral R q))

def project (q : ℕ) : PowerSeries (Cyclic R q) →+ PowerSeries R where
  toFun f := PowerSeries.mk fun n => (coeff n f).coeff 0
  map_zero' := by ext n; simp
  map_add' f g := by ext n; simp

theorem project_coeff (f : PowerSeries (Cyclic R q)) (n : ℕ) :
    coeff n (project q f) = (coeff n f).coeff 0 := by
  simp [project]

theorem project_one (R : Type) [CommRing R] (q : ℕ) :
    project q (1 : PowerSeries (Cyclic R q)) = 1 := by
  ext n
  by_cases hn : n = 0 <;> simp [project_coeff,coeff_one,hn]

theorem tag_coeff (q : ℕ) (f : PowerSeries R) (n : ℕ) :
    coeff n (tag q f) = .single (n : ZMod q) (coeff n f) := by
  rw [tag,RingHom.comp_apply,coeff_rescale,coeff_map,shift_pow]
  change AddMonoidAlgebra.single (n : ZMod q) 1 *
    AddMonoidAlgebra.single 0 (coeff n f) = _
  rw [AddMonoidAlgebra.single_mul_single,add_zero,one_mul]

theorem project_tag (q : ℕ) (f : PowerSeries R) (n : ℕ) :
    coeff n (project q (tag q f)) = if q ∣ n then coeff n f else 0 := by
  simp only [project_coeff,tag_coeff,AddMonoidAlgebra.coeff_single,Finsupp.single_apply,
    ZMod.natCast_eq_zero_iff]

end Minors
end MockCoefficients
