module

public import Mathlib

/-!
# Compact volumes and the weight obstruction for powers of π

The upper bound is unconditional. The general linear implication takes
a matrix coefficient identity on a group and an operator in the linear
span of its joint representation. The Tate application takes finite
period orbit data and operators of bounded weights. The conversion of
arbitrary semialgebraic volumes to periods is outside these statements.
-/

@[expose] public section
noncomputable section
namespace PeriodDimension
open MeasureTheory Set Real MvPolynomial

def f (x : ℝ) := 4/(1+x^2)

def cube (n : ℕ) : Set (Fin n → ℝ) := univ.pi (fun _ => Icc 0 1)

def height {n : ℕ} (x : Fin n → ℝ) := ∏ i, f (x i)

def solid (n : ℕ) : Set ((Fin n → ℝ) × ℝ) :=
  {p | p.1 ∈ cube n ∧ p.2 ∈ Icc 0 (height p.1)}

abbrev Point (n : ℕ) := (Fin n → ℝ) × ℝ

def coord {n : ℕ} (p : Point n) : Option (Fin n) → ℝ
  | none => p.2
  | some i => p.1 i

def basicClosed {n : ℕ} (K : Set (Point n)) : Prop :=
  ∃ S : Finset (MvPolynomial (Option (Fin n)) ℤ),
    ∀ p, p ∈ K ↔ ∀ q ∈ S, aeval (coord p) q ≤ (0 : ℝ)

/-- Theorem 1.1, upper bound. A compact basic closed solid in n+1 real coordinates. -/
theorem upper (n : ℕ) :
    basicClosed (solid n) ∧ IsCompact (solid n) ∧
      volume (solid n) = ENNReal.ofReal (π^n) := by
  sorry

open Submodule
section
variable {G T W : Type} [Group G]
  [AddCommGroup T] [Module ℂ T] [AddCommGroup W] [Module ℂ W]

def joint (ρ : G →* Module.End ℂ T) (σ : G →* Module.End ℂ W) :=
  span ℂ (Set.range fun g => (ρ g, σ g))

def cyclic (ρ : G →* Module.End ℂ T) : Prop :=
  ∀ v : T, v ≠ 0 → span ℂ (Set.range fun g => ρ g v) = ⊤

def bounded (d : ℕ) (Y : Module.End ℂ W) : Prop :=
  span ℂ {w : W | ∃ k : ℕ, k ≤ d ∧ Y w = (k : ℂ) • w} = ⊤

/-- Section 4. All eigenvalues on a simple constituent lie in the indicated weight interval. -/
theorem linear (ρ : G →* Module.End ℂ T) (σ : G →* Module.End ℂ W)
    (hs : cyclic ρ) (r : T →ₗ[ℂ] ℂ) (v : T) (hne : r v ≠ 0)
    (L : Module.End ℂ W →ₗ[ℂ] ℂ) (eq : ∀ g, r (ρ g v) = L (σ g))
    (X : Module.End ℂ T) (Y : Module.End ℂ W) (hj : (X,Y) ∈ joint ρ σ)
    (d : ℕ) (hb : bounded d Y) (a : ℂ) (u : T) (hu : u ≠ 0) (hx : X u = a • u) :
    ∃ k : ℕ, k ≤ d ∧ a = (k : ℂ) := by
  sorry

end

abbrev A := algebraicClosure ℚ ℂ

abbrev EvalPair := Subalgebra A (ℂ × ℂ)

abbrev MatEnd (m : ℕ) := Module.End ℂ (Fin m → ℂ)

variable {G ι : Type} [Group G]

def tate (χ : G →* ℂ) (n : ℕ) : G →* Module.End ℂ ℂ where
  toFun g := (χ g)^n • 1
  map_one' := by simp
  map_mul' g h := by simp [mul_pow, smul_smul, mul_comm]

def relations (R : EvalPair) : Prop := ∀ p ∈ R, p.1 = 0 → p.2 = 0

def periodOrbit (z : ι → ℂ) (s : Finset ι) {m : ℕ} (σ : G →* MatEnd m)
    (χ : G →* ℂ) (L : ι → MatEnd m →ₗ[ℂ] ℂ) : Prop :=
  ∀ g, ∃ R : EvalPair, relations R ∧ ((π:ℂ), χ g * (π:ℂ)) ∈ R ∧
    ∀ i ∈ s, (z i, L i (σ g)) ∈ R

/-- On each finite set of entries, require orbit preservation and a common weight operator. -/
def systems (z : ι → ℂ) (d n : ℕ) : Prop :=
  ∀ s : Finset ι, ∃ (G : Type) (_ : Group G) (m : ℕ) (σ : G →* MatEnd m)
    (χ : G →* ℂ) (L : ι → MatEnd m →ₗ[ℂ] ℂ) (Y : MatEnd m),
    periodOrbit z s σ χ L ∧
    ((n:ℂ) • (1 : Module.End ℂ ℂ), Y) ∈ joint (tate χ n) σ ∧ bounded d Y

/-- Section 4. Exclusion from the span over the algebraic numbers when d is less than n. -/
theorem pi_obstruction (z : ι → ℂ) (d n : ℕ) (h : d < n) (hs : systems z d n) :
    (π:ℂ)^n ∉ span A (Set.range z) := by
  sorry

end PeriodDimension
