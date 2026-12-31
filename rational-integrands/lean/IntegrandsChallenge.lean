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

abbrev FieldOf (s : Set ℂ) := algebraicClosure (IntermediateField.adjoin A s) ℂ

/-- Indices name birational classes. A finite list can use the same class repeatedly. -/
structure Presentations (q : ℕ) where
  genus : ℕ → ℕ
  uses : Finset ℕ → Set ℂ
  mono : Monotone uses
  values : ∀ c, uses c ⊆ S q
  covers : ∀ z ∈ S q, ∃ c, z ∈ uses c

def cost {q : ℕ} (D : Presentations q) (c : Finset ℕ) := ∑ a ∈ c, D.genus a

/-- Finite dimensional ideals, with hit meaning nonzero projection to a simple factor. -/
structure Ideals (m : ℕ) where
  X : Type
  ideal : Set X → Prop
  proj : Fin m → X → Prop
  rank : Set X → ℕ
  full : ideal univ
  onto : ∀ i, ∃ x, proj i x
  strict : ∀ a b, ideal a → ideal b → a ⊆ b → rank b ≤ rank a → a = b
  comm : Set X → Set X → Set X
  bracket : ∀ a b, ideal a → ideal b → ideal (comm a b) ∧ comm a b ⊆ a ∩ b
  simple : ∀ a b i, ideal a → ideal b → (∃ x ∈ a, proj i x) →
    (∃ x ∈ b, proj i x) → ∃ x ∈ comm a b, proj i x

def hit {m : ℕ} (H : Ideals m) (a : Set H.X) (i : Fin m) := ∃ x ∈ a, H.proj i x

/-- Endomorphism data for a simple graded type. Each factor quotient gives an
adjoint submodule. A nonzero composition for distinct factors embeds their tensor. -/
structure Piece (m q : ℕ) (H : Ideals m) where
  ker : Set H.X
  normal : H.ideal ker
  lo : ℕ
  hi : ℕ
  top : hi ≤ q
  curve : Prop
  narrow : curve → hi ≤ 1
  dim : ℕ
  image : Fin m → Set (Module.End ℂ (Fin dim → ℂ))
  adjoint : ∀ i, ¬ hit H ker i → lo + q ≤ hi ∧ (∃ f ∈ image i, f ≠ 0) ∧
    span ℂ {v | ∃ f ∈ image i, ∃ w, f w = v} = ⊤
  tensor : ∀ i j, i ≠ j → ¬ hit H ker i → ¬ hit H ker j →
    ∀ f ∈ image i, ∀ g ∈ image j, f * g ≠ 0 → lo + (q+q) ≤ hi

/-- Projective weight zero slots count simple types on one common model per class.
The kernel acting trivially on all graded pieces acts by strictly triangular matrices. -/
structure Kernel (m q : ℕ) (pg : ℕ → ℕ) (c : Finset ℕ) where
  H : Ideals m
  K : Set H.X
  normal : H.ideal K
  types : Finset ℕ
  piece : ℕ → Piece m q H
  slots : ℕ → Finset ℕ
  degree : ∀ a ∈ c, (slots a).card ≤ pg a
  source : ∀ u ∈ types, ¬ (piece u).curve → (piece u).hi = q → (piece u).lo = 0 →
    ∃ a ∈ c, u ∈ slots a
  triangular : ∀ a, H.ideal a → (∀ u ∈ types, a ⊆ (piece u).ker) →
    ∃ n : ℕ, Nat.rec a (fun _ b => H.comm b b) n ⊆ K

/-- Finite joint systems for the rational two-dimensional column. -/
def columnData (x : Plane) (s : Set ℂ) : Prop := ∀ b : Finset ℂ, (b : Set ℂ) ⊆ s →
  ∃ (J : Kernel 1 11 (fun _ => 0) ∅) (B : Set Plane), x ∈ B ∧
    (hit J.H J.K 0 → stable B E ∧ stable B F) ∧
    ∀ y ∈ B, ∃ H : EvalPair, relations H ∧ (∀ a ∈ b, (a,a) ∈ H) ∧ ∀ i, (x i,y i) ∈ H

/-- Infinitesimal action on the target alone and restriction from every joint system.
The coordinates of v are compact volumes, the rows of M recover target entries. -/
structure System {q : ℕ} (D : Presentations q) (s : Set ℂ) (m : ℕ) where
  T : Ideals m
  n : ℕ
  v : Fin n → ℂ
  positive : ∀ j, v j ∈ volumes q
  diff : T.X → Fin n → ℂ
  M : ℕ → Fin n → ℂ
  detect : ∀ i X, T.proj i X → ∃ k, ∑ j, M k j * diff X j ≠ 0
  extend : ∀ c (b : Finset ℂ), (b : Set ℂ) ⊆ s ∪ D.uses c →
    ∃ (J : Kernel m q D.genus c) (P : Set T.X), T.ideal P ∧
    (∀ i, hit J.H J.K i → hit T P i) ∧
    ∀ X ∈ P, ∃ f : Fin n → ℂ → ℂ,
      (∀ j, f j 0 = v j ∧ Continuous (f j) ∧ HasDerivAt (f j) (diff X j) 0) ∧
      ∀ t, ∃ H : EvalPair, relations H ∧ (∀ a ∈ b, (a,a) ∈ H) ∧
        ∀ j, (v j, f j t) ∈ H

def copies (q : ℕ) := ∀ (n : ℕ) (v : Fin n → ℂ), 0 < n → (∀ j, v j ∈ volumes q) →
  ∀ t : ℕ, 0 < t → (∑ j, (t:ℂ)^j.val * v j) ∈ volumes q

theorem area_powers (C : Calculus)
    (prod : ∀ d e z w, z ∈ S d → w ∈ S e → z*w ∈ S (d+e))
    (q : ℕ) (hq : 1 ≤ q) (data : ellipticData q) :
    minimum S (area^q) q ∧ minimum R (area^q) (q+1) := by
  sorry

theorem independent_volumes (q : ℕ) (hq : 2 ≤ q) (extra : Set ℂ) (D : Presentations q)
    (cp : copies q) (slice : volumes q ⊆ S q)
    (fam : ∀ m, 0 < m → Nonempty (System D ((R q : Set ℂ) ∪ extra) m)) :
    ∃ f : ℕ → ℂ, (∀ i, f i ∈ volumes q ∧ f i ∈ S q) ∧
      AlgebraicIndependent (FieldOf ((R q : Set ℂ) ∪ extra)) f := by
  sorry

theorem critical_values (C : Calculus) (extra : Set ℂ) (x : Plane)
    (hx : x ≠ 0) (entries : ∀ i, x i ∈ S 11) (hb : brown x)
    (data : columnData x ((R 11 : Set ℂ) ∪ extra)) :
    AlgebraicIndependent (FieldOf ((R 11 : Set ℂ) ∪ extra)) ![critical 10,(π:ℂ) * critical 9] ∧
    ∀ j : Index, Transcendental (FieldOf ((R 11 : Set ℂ) ∪ extra)) (scaled j) ∧
      minimum S (scaled j) 11 ∧ minimum R (scaled j) 12 := by
  sorry

theorem one_volume (q m : ℕ) (hq : 2 ≤ q) (hm : 0 < m) (extra : Set ℂ) (D : Presentations q)
    (cp : copies q) (slice : volumes q ⊆ S q) (T : System D ((R q : Set ℂ) ∪ extra) m) :
    ∃ z ∈ volumes q, z ∈ S q ∧ ∀ c, cost D c < m → ∀ u ⊆ D.uses c,
      Transcendental (FieldOf (((R q : Set ℂ) ∪ extra) ∪ u)) z := by
  sorry

end Integrands
