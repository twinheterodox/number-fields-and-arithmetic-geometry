module

public import OnoSums.Interpolate

@[expose] public section
noncomputable section
namespace OnoSums

/-- Nonzero ideal generators, with repetitions by units. Coordinates
are relative to an integral basis of the inverse ideal. The factor w
includes the unit multiplicity and the class norm to the power -s.
M is divisible by the twist denominator and clears the conductor. -/
structure IdealExpansion where
  I : Type
  fin : Fintype I
  Y : Type
  cls : Y → I
  x : Y → ℤ
  y : Y → ℤ
  z : Y → ℂ
  a : I → ℤ
  b : I → ℤ
  c : I → ℤ
  M : ℕ
  modulus : NeZero M
  w : I → ℂ → ℂ
  eps : I → ZMod M → ZMod M → A
  phase : ZMod M → A

namespace IdealExpansion
variable (d : IdealExpansion)

abbrev Index := d.I × ZMod d.M × ZMod d.M

abbrev indices : Fintype d.Index :=
  let _ := d.fin
  let _ := d.modulus
  inferInstanceAs (Fintype (d.I × ZMod d.M × ZMod d.M))

def residue (v : d.Y) : d.Index := (d.cls v,d.x v,d.y v)

def normForm (v : d.Y) : ℤ :=
  d.a (d.cls v) * d.x v ^ 2 + d.b (d.cls v) * d.x v * d.y v + d.c (d.cls v) * d.y v ^ 2

def raw (v : d.Y) (s : ℂ) :=
  d.w (d.cls v) s * (d.eps (d.cls v) (d.x v) (d.y v) : ℂ) * (d.phase (d.normForm v) : ℂ)

def weight (i : d.Index) (s : ℂ) :=
  d.w i.1 s * (d.eps i.1 i.2.1 i.2.2 : ℂ) *
    (d.phase ((d.a i.1 : ZMod d.M) * i.2.1 ^ 2 + (d.b i.1 : ZMod d.M) * i.2.1 * i.2.2 +
      (d.c i.1 : ZMod d.M) * i.2.2 ^ 2) : ℂ)

theorem periodic (v : d.Y) (s : ℂ) : d.raw v s = d.weight (d.residue v) s := by
  simp [raw,weight,residue,normForm]

theorem algebraic {l : ℕ} (h : ∀ i, d.w i l ∈ A) (i : d.Index) : d.weight i l ∈ A :=
  A.mul_mem (A.mul_mem (h _) (d.eps _ _ _).property) (d.phase _).property

end IdealExpansion
end OnoSums
