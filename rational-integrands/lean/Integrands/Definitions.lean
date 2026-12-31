module

public import Mathlib

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section
namespace Integrands
open MeasureTheory Real Set Submodule

abbrev A := algebraicClosure ℚ ℂ
abbrev Space (n : ℕ) := Fin n → ℝ

/-- Boolean combinations of polynomial tests with real algebraic coefficients. -/
def semi {n : ℕ} (s : Set (Space n)) : Prop :=
  ∃ (m : ℕ) (p : Fin m → MvPolynomial (Fin n) (algebraicClosure ℚ ℝ))
    (test : (Fin m → Prop) → Prop), ∀ x, x ∈ s ↔ test (fun i => MvPolynomial.aeval x (p i) ≤ (0 : ℝ))

def graph {n : ℕ} (D : Set (Space n)) (f : Space n → ℝ) : Set (Space (n+1)) :=
  {y | Fin.tail y ∈ D ∧ y 0 = f (Fin.tail y)}

def rational {n : ℕ} (D : Set (Space n)) (f : Space n → ℝ) : Prop :=
  ∃ p r : MvPolynomial (Fin n) (algebraicClosure ℚ ℝ), ∀ x ∈ D,
    MvPolynomial.aeval x r ≠ (0 : ℝ) ∧ f x = MvPolynomial.aeval x p / MvPolynomial.aeval x r

def integrals (q : ℕ) (test : Set (Space q) → (Space q → ℝ) → Prop) :=
  span A {z : ℂ | ∃ D f, semi D ∧ test D f ∧ IntegrableOn f D ∧
    z = ((∫ x in D, f x : ℝ) : ℂ)}

def R (q : ℕ) := integrals q rational
def S (q : ℕ) := integrals q (fun D f => semi (graph D f))

def volumes (q : ℕ) : Set ℂ := {z | ∃ D : Set (Space (q+1)), semi D ∧ IsCompact D ∧
  0 < volume.real D ∧ z = (volume.real D : ℂ)}

def area : ℂ := ((∫ u in Icc (0:ℝ) 1,
  2 / √((u^2+(1-u)^2)*(2*u^2+3*(1-u)^2)) : ℝ) : ℂ)

def minimum (T : ℕ → Submodule A ℂ) (z : ℂ) (n : ℕ) :=
  z ∈ T n ∧ ∀ d < n, z ∉ T d

structure Calculus : Prop where
  rationalGraph : ∀ d, R d ≤ S d
  subgraph : ∀ d, S d ≤ R (d+1)

abbrev EvalPair := Subalgebra A (ℂ × ℂ)
def relations (B : EvalPair) : Prop := ∀ a ∈ B, a.1 = 0 → a.2 = 0

section
variable {G T W : Type} [Group G]
  [AddCommGroup T] [Module ℂ T] [AddCommGroup W] [Module ℂ W]

def joint (ρ : G →* Module.End ℂ T) (σ : G →* Module.End ℂ W) :=
  span ℂ (Set.range fun g => (ρ g, σ g))

def cyclic (ρ : G →* Module.End ℂ T) : Prop :=
  ∀ v : T, v ≠ 0 → span ℂ (Set.range fun g => ρ g v) = ⊤

end

/-- Joint comparison on the symmetric power and a rational presentation.
The simultaneous extreme weight projectors act on both representations. -/
def ellipticData (q : ℕ) : Prop := ∀ z ∈ R q,
  ∃ (G : Type) (_ : Group G) (n m : ℕ)
    (ρ : G →* Module.End ℂ (Fin n → ℂ)) (σ : G →* Module.End ℂ (Fin m → ℂ))
    (v : Fin n → ℂ) (r : (Fin n → ℂ) →ₗ[ℂ] ℂ) (L : Module.End ℂ (Fin m → ℂ) →ₗ[ℂ] ℂ)
    (P Q : Module.End ℂ (Fin n → ℂ)) (U V : Module.End ℂ (Fin m → ℂ))
    (B : Submodule ℂ (Fin m → ℂ)),
    cyclic ρ ∧ r v = area^q ∧ r v ≠ 0 ∧ L 1 = z ∧
    (∀ g, ∃ H : EvalPair, relations H ∧ (r v, r (ρ g v)) ∈ H ∧ (L 1, L (σ g)) ∈ H) ∧
    (P,U) ∈ joint ρ σ ∧ (Q,V) ∈ joint ρ σ ∧ P ≠ 0 ∧ Q ≠ 0 ∧
    (∀ g, ∀ b ∈ B, σ g b ∈ B) ∧ (∀ b, U b ∈ B) ∧ (∀ b ∈ B, V b = 0)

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

def scaled (s : Index) : ℂ := (π:ℂ)^(10-s.val) * critical s

abbrev Square (m : ℕ) := Matrix (Fin m) (Fin m) ℂ
def E : Square 2 := !![0,1;0,0]
def F : Square 2 := !![0,0;1,0]
def stable (B : Set Plane) (M : Square 2) : Prop :=
  ∀ x ∈ B, ∀ t : ℂ, x + t • M.mulVec x ∈ B

end Integrands
