module

public import Mathlib

@[expose] public section
noncomputable section
namespace PeriodDimension
open MeasureTheory Set Real

def f (x : ℝ) := 4/(1+x^2)

abbrev A := algebraicClosure ℚ ℂ

abbrev Plane := Fin 2 → ℂ

/-- The index s is zero based. Its critical integer is s.val+1. -/
abbrev Index := Fin 11

def delta (y : ℝ) : ℝ :=
  let q := Real.exp (-2*π*y)
  q * ∏' n : ℕ, (1-q^(n+1))^24

def completed (s : Index) : ℝ := ∫ y in Ioi (0:ℝ), delta y * y^s.val

/-- The critical value in its Mellin representation. -/
def critical (s : Index) : ℂ :=
  ((2:ℂ)^(s.val+1) / (s.val.factorial:ℂ)) * (π:ℂ)^(s.val+1) * completed s

def side (s : Index) : Fin 2 := ⟨s.val % 2,Nat.mod_lt _ (by decide)⟩

def evenPart : Index → A := ![-36/691,0,1,0,-3,0,3,0,-1,0,36/691]
def oddPart : Index → A := ![0,4,0,-25,0,42,0,-25,0,4,0]

/-- Brown's polynomial with the twist restored in the column x.
The two coordinates of w are ω₊ and iω₋. -/
def brown (x : Plane) : Prop :=
  ∃ (j : A) (w : Plane), (j:ℂ) = Complex.I ∧
    (∀ i, x i = (2 * (π:ℂ) * (j:ℂ))^11 * w i) ∧
    ∀ s : Index, (j:ℂ)^(10-s.val) * (Nat.choose 10 s.val:ℂ) * completed s =
      (evenPart s : ℂ) * w 0 + (oddPart s : ℂ) * w 1

def elliptic (t : ℝ) : ℝ :=
  ∫ x in Icc (0:ℝ) 1, 1 / √((1-x^2)*(1-t*x^2))

def axis (t : ℝ) : ℝ := elliptic (1-t) / elliptic t

def slope (t : ℝ) : ℝ := -π / (4*t*(1-t)*(elliptic t)^2)

/-- Jacobi inversion on the imaginary axis, theta identities
and the derivative from Legendre's relation. -/
def jacobi : Prop :=
  BijOn axis (Ioo (0:ℝ) 1) (Ioi 0) ∧
  ∀ t ∈ Ioo (0:ℝ) 1, 0 < elliptic t ∧ HasDerivAt axis (slope t) t ∧
    ∃ a b c η : ℝ, delta (axis t) = η^24 ∧ 2*η^3 = a*b*c ∧
      a^4 = t*b^4 ∧ c^4 = (1-t)*b^4 ∧ b^2 = 2 * elliptic t / π

end PeriodDimension
