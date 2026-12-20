module

public import Mathlib

/-!
# Periods and semialgebraic volumes

The upper bound for powers of π is unconditional. The lower bounds,
independent sequence and critical values use the explicit geometric,
period orbit and modular hypotheses in the respective signatures.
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

def tate (χ : G →* ℂ) (n : ℕ) : G →* Module.End ℂ ℂ :=
  (algebraMap ℂ (Module.End ℂ ℂ)).toMonoidHom.comp (χ ^ n)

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

namespace PeriodDimension
open MeasureTheory Set Real Submodule

section
open MvPolynomial

abbrev RealAlg := algebraicClosure ℚ ℝ

def semi {d : ℕ} (K : Set (Point d)) : Prop :=
  ∃ S : Finset (MvPolynomial (Option (Fin d)) RealAlg),
    ∀ x y : Point d, (∀ q ∈ S, (aeval (coord x) q ≤ (0 : ℝ) ↔
      aeval (coord y) q ≤ (0 : ℝ))) → (x ∈ K ↔ y ∈ K)

def volumes (d : ℕ) : Set ℂ :=
  {z | ∃ K : Set (Point d), semi K ∧ volume K ≠ ⊤ ∧ z = ((volume K).toReal : ℂ)}

def compactVolumes (d : ℕ) : Set ℂ :=
  {z | ∃ K : Set (Point d), semi K ∧ IsCompact K ∧ z = ((volume K).toReal : ℂ)}

def minimum (n : ℕ) (z : ℂ) : Prop :=
  z ∈ compactVolumes n ∧ ∀ d, d < n → z ∉ volumes d

def effective (z : ℂ) : Prop := ∃ d, z ∈ volumes d

def volumeField (d : ℕ) := IntermediateField.adjoin A (volumes d)

end

def cylinders : Prop := ∀ d (K : Set (Point d)), semi K → MeasurableSet K ∧
  ∃ (n : ℕ) (l u : (Fin d → ℝ) → Fin n → ℝ),
    semi {p : Point d | p.2 = ∑ i, (u p.1 i - l p.1 i)} ∧
    ∀ x, volume (Prod.mk x ⁻¹' K) < ⊤ →
      (∀ i, l x i ≤ u x i) ∧ Pairwise (Function.onFun Disjoint (fun i => Ioc (l x i) (u x i))) ∧
      Prod.mk x ⁻¹' K =ᵐ[volume] ⋃ i, Ioc (l x i) (u x i)

structure Chart where
  dim : ℕ
  value : ℂ
  orders : Set ℤ

def orthant (k : ℕ) (e : ℤ) : Prop :=
  ∃ (b : ℝ) (D : Set (Fin k → ℝ)) (f : Point k → ℝ), 0 < b ∧ volume D ≠ 0 ∧
    Integrable f ((volume.restrict D).prod (volume.restrict (Ioo 0 b))) ∧
    ∀ y ∈ D, ∃ u : ℝ → ℝ, ContinuousOn u (Icc 0 b) ∧
      (∀ x ∈ Icc 0 b, u x ≠ 0) ∧ ∀ x ∈ Ioo (0 : ℝ) b, f (y,x) = u x * x ^ (e : ℝ)

structure Resolution (P : ℕ → Set ℂ) where
  charts : Set Chart
  pullback : ∀ d (h : (Fin d → ℝ) → ℝ), semi {p : Point d | p.2 = h p.1} →
    Integrable h → (((∫ x, h x) : ℝ) : ℂ) ∈ span A
      (Chart.value '' {C ∈ charts | C.dim ≤ d ∧ ∀ e ∈ C.orders, orthant (C.dim - 1) e})
  comparison : ∀ C ∈ charts, (∀ e ∈ C.orders, 0 ≤ e) →
    ∀ d, C.dim ≤ d → C.value ∈ span A (P d)

def strata {m : ℕ} (Y : MatEnd m) (d : ℕ) : Prop :=
  span ℂ {v | ∃ r a j : ℕ, r+a ≤ d ∧ j ≤ r ∧ Y v = ((j+a : ℕ) : ℂ) • v} = ⊤

def tateData (P : ℕ → Set ℂ) : Prop :=
  ∀ d (n : ℕ) (s : Finset (P d)), ∃ (G : Type) (_ : Group G) (m : ℕ) (σ : G →* MatEnd m)
    (χ : G →* ℂ) (L : P d → MatEnd m →ₗ[ℂ] ℂ) (Y : MatEnd m),
    periodOrbit (fun i : P d => i.val) s σ χ L ∧
    ((n:ℂ) • (1 : Module.End ℂ ℂ), Y) ∈ joint (tate χ n) σ ∧ strata Y d

theorem pi_minimum {P : ℕ → Set ℂ} (hc : cylinders) (R : Resolution P) (ht : tateData P)
    (n : ℕ) (_hn : 1 ≤ n) : minimum n ((π:ℂ)^n) := by
  sorry

section
variable {k : ℕ}

def under (D : Set (Fin k → ℝ)) (g : (Fin k → ℝ) → ℝ) : Set (Point k) :=
  {p | p.1 ∈ D ∧ 0 ≤ p.2 ∧ p.2 ≤ g p.1}

def pieces (d : ℕ) : Set ℂ := {z | ∃ (k : ℕ) (D : Set (Fin k → ℝ)) (g : (Fin k → ℝ) → ℝ),
  k ≤ d ∧ IsCompact D ∧ ContinuousOn g D ∧ semi {p : Point k | p.1 ∈ D ∧ p.2 = g p.1} ∧
    z = ((∫ x in D, g x) : ℝ)}

def signedGraphs : Prop :=
  ∀ k (D : Set (Fin k → ℝ)) (g : (Fin k → ℝ) → ℝ),
    semi {p : Point k | p.1 ∈ D ∧ p.2 = g p.1} →
    semi (under D (fun x => max (g x) 0)) ∧ semi (under D (fun x => max (-g x) 0))

end

abbrev Square (m : ℕ) := Matrix (Fin m) (Fin m) ℂ

def bracket {n : ℕ} (x y : Square n) := x*y - y*x

structure Tangent (m p r : ℕ) where
  lie : Submodule ℂ (Square 2 × Square m × Square p × Square r)
  comm : ∀ {a b c d u v w z}, (a,b,c,d) ∈ lie → (u,v,w,z) ∈ lie →
    (bracket a u, bracket b v, bracket c w, bracket d z) ∈ lie

section
variable {m p r : ℕ}
namespace Tangent

def projects (T : Tangent m p r) (X : Square 2) : Prop :=
  ∃ b c d, (X,b,c,d) ∈ T.lie

def supported (T : Tangent m p r) (X : Square 2) : Prop :=
  ∃ b c, (X,b,c,0) ∈ T.lie

end Tangent
end

abbrev Plane := Fin 2 → ℂ

structure Orbit (x : Plane) (s : Finset ℂ) (m p r : ℕ) where
  T : Tangent m p r
  basis : Plane ≃ₗ[ℂ] Plane
  points : Set (Plane × Square m × Square p × Square r)
  start : (basis x,1,1,1) ∈ points
  flow : ∀ a b c f, (a,b,c,f) ∈ T.lie → a*a = 0 → b*b = 0 → c*c = 0 → f*f = 0 →
    ∀ y g h k, (y,g,h,k) ∈ points → ∀ t : ℂ,
      (y + t • a.mulVec y, g + t • (b*g), h + t • (c*h), k + t • (f*k)) ∈ points
  readout : ℂ → (Square m × Square p × Square r) →ₗ[ℂ] ℂ
  period : ∀ y g h k, (y,g,h,k) ∈ points →
    ∃ R : EvalPair, relations R ∧ (∀ z ∈ s, (z,readout z (g,h,k)) ∈ R) ∧
      ∀ i, (x i, basis.symm y i) ∈ R
  entries : ∀ z ∈ s, readout z (1,1,1) = z

section
open IntermediateField

abbrev Word (n : ℕ) := Fin n → ℝ → ℂ

abbrev Words := (n : ℕ) → Set (Word n)

def iterated {n : ℕ} (w : Word n) : ℂ :=
  ∫ t : Fin n → ℝ in {t | StrictMono t ∧ ∀ i, t i ∈ Ioo 0 1}, ∏ i, w i (t i)

def curves (W : Words) : Set ℂ := {z | ∃ n, ∃ w ∈ W n, z = iterated w}

def chen (W D : Words) : Prop := ∀ n, ∀ w ∈ W n, w ∈ D n ∨
  ∃ (u : (i : Fin (n+1)) → Word i.val) (v : (i : Fin (n+1)) → Word (n-i.val)),
    (∀ i, u i ∈ D i.val ∧ v i ∈ D (n-i.val)) ∧
    iterated w = ∑ i, iterated (u i) * iterated (v i)

def enlarged (d : ℕ) (W : Words) := algebraicClosure (adjoin A (volumes d ∪ curves W)) ℂ

end

section
variable {m p r : ℕ}

def Tangent.hodge (T : Tangent m p r) (d : ℕ) : Prop :=
  ∃ (dim cod j : Fin m → ℕ) (c : Square p) (z : Square r),
    (∀ i, dim i + cod i ≤ d ∧ j i ≤ dim i) ∧
    (Matrix.diagonal ![((d+1:ℕ) : ℂ),0],
      Matrix.diagonal (fun i => ((j i + cod i : ℕ) : ℂ)), c, z) ∈ T.lie

def Tangent.graded (T : Tangent m p r) : Prop :=
  ∀ i j : Fin p, j ≤ i → ∃ L : Square m →ₗ[ℂ] ℂ,
    ∀ a b c z, (a,b,c,z) ∈ T.lie → c i j = L b

end

structure Conductor where
  inertia : Set (Square 2)
  cod : ℕ
  swan : ℕ
  exponent : cod + swan = 1
  det : ∀ g ∈ inertia, g.det = 1
  tame : (∀ g ∈ inertia, g = 1) → cod = 0 ∧ swan = 0
  fixed : cod ≤ 1 → ∃ v : Plane, v ≠ 0 ∧ ∀ g ∈ inertia, g.mulVec v = v

def splits (g : Square 2) : Prop :=
  ∃ (n : ℕ) (a b : Square 2) (w : Plane),
    0 < n ∧ a*b = 1 ∧ b*a = 1 ∧ g^n = a * Matrix.diagonal w * b

def Tangent.inertiaLift {m p r : ℕ} (T : Tangent m p r) (C : Conductor) : Prop :=
  ∀ N : Square 2, ∃ equations : Set (Polynomial ℂ),
    (∀ (n : ℕ) (g : Square 2), g ∈ C.inertia → g^n - 1 = (n : ℂ) • N →
      ∀ f ∈ equations, Polynomial.eval (n:ℂ) f = 0) ∧
    ((∀ t, ∀ f ∈ equations, Polynomial.eval t f = 0) → T.supported N)

def Tangent.full {m p r : ℕ} (T : Tangent m p r) : Prop :=
  ∀ a : Square 2, a.trace = 0 → T.projects a

structure ModularFamily (d : ℕ) (P : ℕ → Set ℂ) (D : Words) where
  available : ℕ → Prop
  ross : ∃ bound, ∀ q : ℕ, Nat.Prime q → bound ≤ q → available q
  ramification : Finset ℂ → ℕ
  scholl : ∀ q : ℕ, Nat.Prime q → 2 < q → available q →
    ∃ (x : Plane) (C : Conductor), x ≠ 0 ∧ (∀ i, x i ∈ span A (pieces (d+1))) ∧
    ∀ U : Finset ℂ, (U : Set ℂ) ⊆ P (d+1) → ramification U < q →
    ∀ s : Finset ℂ, (s : Set ℂ) ⊆ (P d ∪ curves D) ∪ (U : Set ℂ) →
    ∃ (m p r : ℕ) (O : Orbit x s m p r), O.T.hodge d ∧ O.T.graded ∧
      O.T.inertiaLift C ∧ ((∀ g ∈ C.inertia, splits g) ∨ O.T.full)

section
variable {d : ℕ} {P : ℕ → Set ℂ} {D W : Words}

theorem volume_tower (_hd : 1 ≤ d) (hc : cylinders) (R : Resolution P) (hq : signedGraphs)
    (h : chen W D) (M : ModularFamily d P D) :
    ∃ f : ℕ → ℂ, (∀ i, minimum (d+1) (f i)) ∧ AlgebraicIndependent (enlarged d W) f := by
  sorry

end

abbrev Index := Fin 11

def delta (y : ℝ) : ℝ :=
  let q := Real.exp (-2*π*y)
  q * ∏' n : ℕ, (1-q^(n+1))^24

def completed (s : Index) : ℝ := ∫ y in Ioi (0:ℝ), delta y * y^s.val

def critical (s : Index) : ℂ :=
  ((2:ℂ)^(s.val+1) / (s.val.factorial:ℂ)) * (π:ℂ)^(s.val+1) * completed s

def side (s : Index) : Fin 2 := ⟨s.val % 2,Nat.mod_lt _ (by decide)⟩

def evenPart : Index → A := ![-36/691,0,1,0,-3,0,3,0,-1,0,36/691]

def oddPart : Index → A := ![0,4,0,-25,0,42,0,-25,0,4,0]

def brown (x : Plane) : Prop :=
  ∃ (j : A) (w : Plane), (j:ℂ) = Complex.I ∧
    (∀ i, x i = (2 * (π:ℂ) * (j:ℂ))^11 * w i) ∧
    ∀ s : Index, (j:ℂ)^(10-s.val) * (Nat.choose 10 s.val:ℂ) * completed s =
      (evenPart s : ℂ) * w 0 + (oddPart s : ℂ) * w 1

def levelOne (x : Plane) (P : ℕ → Set ℂ) (D : Words) : Prop :=
  x ≠ 0 ∧ ∀ s : Finset ℂ, (s : Set ℂ) ⊆ P 10 ∪ curves D →
    ∃ (m p : ℕ) (O : Orbit x s m p 0), O.T.hodge 10 ∧ O.T.graded ∧ O.T.full

def twistData (x : Plane) (P : ℕ → Set ℂ) (e : ℕ) : Prop :=
  ∀ d (s : Finset (P d)), ∃ (G : Type) (_ : Group G) (m : ℕ)
    (ρ : G →* MatEnd 2) (σ : G →* MatEnd m) (χ : G →* ℂ)
    (L : P d → MatEnd m →ₗ[ℂ] ℂ) (X : MatEnd 2) (Y : MatEnd m) (u : Plane),
    cyclic ρ ∧ u ≠ 0 ∧ X u = 0 ∧ (X - (e:ℂ) • (1 : MatEnd 2),Y) ∈ joint ρ σ ∧
    strata Y d ∧ ∀ g : G, ∃ R : EvalPair, relations R ∧ ((π:ℂ), χ g * (π:ℂ)) ∈ R ∧
      (∀ i ∈ s, (i.val, L i (σ g)) ∈ R) ∧ ∀ i, (x i,(χ g)^e * ρ g x i) ∈ R

def elliptic (t : ℝ) : ℝ :=
  ∫ x in Icc (0:ℝ) 1, 1 / √((1-x^2)*(1-t*x^2))

def axis (t : ℝ) : ℝ := elliptic (1-t) / elliptic t

def slope (t : ℝ) : ℝ := -π / (4*t*(1-t)*(elliptic t)^2)

def jacobi : Prop :=
  BijOn axis (Ioo (0:ℝ) 1) (Ioi 0) ∧
  ∀ t ∈ Ioo (0:ℝ) 1, 0 < elliptic t ∧ HasDerivAt axis (slope t) t ∧
    ∃ a b c η : ℝ, delta (axis t) = η^24 ∧ 2*η^3 = a*b*c ∧
      a^4 = t*b^4 ∧ c^4 = (1-t)*b^4 ∧ b^2 = 2 * elliptic t / π

variable {x : Plane} {P : ℕ → Set ℂ} {D W : Words}

theorem critical_field (h : brown x) (hq : signedGraphs)
    (hc : ∀ i, x i ∈ span A (pieces 11)) (s : Index) : critical s ∈ volumeField 11 := by
  sorry

theorem critical_parity (hb : brown x) (hl : levelOne x P D) (hc : cylinders)
    (R : Resolution P) (h : chen W D) (s t : Index) :
    AlgebraicIndependent (enlarged 10 W) ![critical s,critical t] ↔
      (s.val+1) % 2 ≠ (t.val+1) % 2 := by
  sorry

theorem critical_compact (hj : jacobi) : critical 10 ∈ compactVolumes 11 := by
  sorry

theorem critical_minimum (hj : jacobi) (hb : brown x) (hl : levelOne x P D)
    (hc : cylinders) (R : Resolution P) : minimum 11 (critical 10) := by
  sorry

theorem critical_effective (hj : jacobi) (hb : brown x) (hl : levelOne x P D)
    (hc : cylinders) (R : Resolution P)
    (ht : ∀ e, 0 < e → e ≤ 10 → twistData x P e) (s : Index) :
    effective (critical s) ↔ s.val + 1 = 11 := by
  sorry

end PeriodDimension
