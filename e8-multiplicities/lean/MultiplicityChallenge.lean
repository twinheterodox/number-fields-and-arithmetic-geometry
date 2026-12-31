module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Field.GeomSum

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section

namespace Multiplicity
open Finset

/-- Two ternary choices, in dual bases for the labels and frequencies. -/
abbrev D := Fin 3 × Fin 3

abbrev Labels (k : ℕ) := Fin (k + 1) → D

def dot (d a : D) := d.1 * a.1 + d.2 * a.2
variable {k : ℕ}

def total (x : Labels k) : D := ∑ i, x i

def diagonal (a : D) : Labels k := fun _ => a

def pairing (x b : Labels k) := ∑ i, dot (x i) (b i)

/-- Trace from the third cyclotomic field to the rationals. -/
def cosine (i : Fin 3) : ℝ := if i = 0 then 2 else -1
open Finset
variable {k : ℕ} {m : Labels k → ℕ}

def firstLabel : D := (1, 0)

def sample : Labels k := fun i => if i = 0 then firstLabel else 0

def law (m : Labels k → ℕ) (s : ℕ) : Prop :=
  ∀ x, m x = s + if total x = 0 then 1 else 0
open Finset

/-- A Jacquet orbit with its multiplicity, stabilizer, and matching chambers.
Index copies and choices in the marked means separately. -/
structure Row where
  mult : ℕ
  stab : ℕ
  chambers : ℕ
  pos : 0 < stab
  transporters : chambers * stab = 432
variable {k : ℕ}

def Row.weight (k : ℕ) (r : Row) : ℝ :=
  r.mult / (r.stab * (3 : ℝ)^(k+1))

def Row.raw (k : ℕ) (r : Row) : ℝ :=
  r.chambers * r.mult / (3 : ℝ)^(k+1)

/-- Residual terms in the second stabilization, grouped at a mark
where the adjoint action is nontrivial. Two real coordinates for each scalar. -/
structure Residual where
  size : ℕ
  freq : Fin size → Fin 3
  noncentral : ∀ i, freq i ≠ 0
  rePart : Fin size → ℝ
  other : Fin size → ℝ

def Residual.mean (r : Residual) : ℝ :=
  ∑ i, (∑ j : Fin 3, (r.rePart i * cosine (j * r.freq i) +
    r.other i * cosine (j * r.freq i + 1))) / 3

/-- H has six nontrivial frequencies and J has two. -/
def kind (a : D) : ℕ := if a = 0 then 0 else if a.1 = 0 then 2 else 1

/-- Ordinary stabilization with identity contribution left free.
The phase of the moving embedding is read in dual bases. -/
structure Ordinary (m : Labels k → ℕ) where
  count : Labels k → ℕ
  row : (b : Labels k) → Fin (count b) → Row
  split : ∀ b, 0 < count b → ∃ y, y ≠ 0 ∧ ∀ i, kind (b i) = y
  residual : Labels k → Residual
  identity : ℝ
  transfer : ∀ x, 2 * 432 * (m x : ℝ) = identity +
    ∑ b, cosine (pairing x b) *
      ((∑ t, (row b t).raw k) - (residual b).mean) / 3
variable {m : Labels k → ℕ}

def Ordinary.mass (o : Ordinary m) (b : Labels k) : ℝ :=
  3 * ∑ t, (o.row b t).weight k

/-- Paired full norm terms and proper transfer terms in each stabilized
expansion. For a nontrivial character of the nine shifts one can sum
over cosets of a three-element direction on which it is nontrivial. -/
structure NormExpansion (center : ℕ) (lower upper : ℝ) where
  classes : ℕ
  volume : Fin classes → ℝ
  stable : Fin classes → ℝ
  shintani : Fin classes → ℝ
  flag : ∀ i, shintani i = stable i
  downstairs : Residual
  upstairs : Residual
  ordinary : lower = (∑ i, volume i * stable i) + downstairs.mean
  twisted : upper = (∑ i, volume i * shintani i) / center + upstairs.mean
open Finset

/-- Primitive central exponent and number of roots of grade one. -/
def branching (r d : ℕ) : Prop :=
  (r,d) ∈ [(2,8), (4,16), (2,32), (4,64), (4,16), (3,27), (2,56)]

/-- Constraints from logarithmic growth, simple poles and central characters
on a support with nonempty proper Levi roots. -/
def poles (b : ℕ) : Prop :=
  (∃ a p : ℕ, 2 ≤ a ∧ a*a ≤ p ∧ p ≤ Nat.gcd a b) ∨
  (∃ r d p : ℕ, branching r d ∧ d ≤ p ∧ p ≤ Nat.gcd (2*r) b)

/-- Aggregated terms from inducing supports with nonempty root system. -/
structure Induced where
  degree : ℕ
  value : ℝ
  criterion : value ≠ 0 → poles degree
open Finset
variable {k : ℕ} {m : Labels k → ℕ}

/-- Real parts of twisted toral returns. Inactive orbits are padded with
zero. The inertia code records the type and the smaller Weyl orbit. -/
structure Returns (b : Labels k) where
  order : ℕ
  pos : 0 < order
  inertia : D → ℕ
  regular : Function.Injective inertia
  value : D → Fin order → ℝ
  unitary : ∀ a j, value a j ≤ 1
  principalSeries : ∀ a j, value a j ≠ 0 → ∀ i, inertia a = inertia (b i)

def Returns.trace {b : Labels k} (r : Returns b) : ℝ :=
  (∑ a, ∑ j, r.value a j) / r.order / 9

/-- Central characters distinguish the three twists of a pullback.
The lower listing may include other rows and other systems. -/
structure Cyclic (o : Ordinary m) (b : Labels k) where
  size : ℕ
  lower : Fin size → ℝ
  nonneg : ∀ i, 0 ≤ lower i
  lift : Fin 3 → Fin (o.count b) → Fin size
  central : Fin size → Fin 3
  restriction : ∀ j t, central (lift j t) = j
  pullback : ∀ j, Function.Injective (lift j)
  jacquet : ∀ j t, lower (lift j t) = (o.row b t).weight k
  upper : Returns b
  other : Induced
  stabilization : NormExpansion 9 (∑ i, lower i) (other.value + upper.trace)
variable {o : Ordinary m} {b : Labels k}

/-- Cyclic comparison is needed only for tuples of common proper type. -/
def Comparisons (o : Ordinary m) :=
  ∀ b, (∃ y, y ≠ 0 ∧ ∀ i, kind (b i) = y) → Cyclic o b
open Finset
variable {k : ℕ} {m : Labels k → ℕ}

/-- Marked primes for one of the two actions. The field and the common
generator for all inertia identifications belong to the realization. -/
structure Marks (k : ℕ) where
  n : ℕ
  h : ℕ
  allowed : (n = 133 ∧ h = 23) ∨ (n = 247 ∧ h = 42)
  p : Fin (k+1) → ℕ
  distinct : Function.Injective p
  prime : ∀ i, Nat.Prime (p i)
  large : ∀ i, 30 < p i
  action : ∀ i, p i % n = h
  inversion : ∀ i, p i % 3 = 2

def regularNine (n h : ℕ) : Prop :=
  (∀ i j : Fin 9, h^i.val % n = h^j.val % n → i = j) ∧
  h^9 % n = 1 ∧ (∑ i : Fin 9, h^i.val) % n = 0

/-- Squared difference of regular orbit sums in Green's parametrization. -/
structure OrbitTest (p : ℕ) where
  sameOrbit : Prop
  energy : ℝ
  orthogonal : ¬ sameOrbit → energy = 18 * ((p : ℝ)^9 - 1)
  exceptional : energy ≤ 324 * ((p : ℝ)^3 - 1)

/-- A vector in the matched level of a linear cusp. Translation changes
the determinant component mod cubes and preserves the level and exponent.
Nonzero restriction to the identity part can be detected on a summand. -/
structure Linear (o : Ordinary m) where
  Vector : Type
  value : Vector → Fin 3 → Prop
  nonzero : ∃ v j, value v j
  translate : Fin 3 → Vector → Vector
  moves : ∀ v i j, value v (i+j) → value (translate j v) i
  component : Vector → Fin (o.count (diagonal firstLabel)) → ℝ
  evaluation : ∀ v, value v 0 → ∑ t, component v t ≠ 0
  support : ∀ v t, (o.row (diagonal firstLabel) t).mult = 0 → component v t = 0

/-- The cyclic induction and level-zero correspondence inputs are invoked
only with full orbit, trivial determinant and all reference labels matched. -/
structure Induction (f : Marks k) (o : Ordinary m) where
  localTest : ∀ i, OrbitTest (f.p i)
  induction : regularNine f.n f.h → (∀ i, (localTest i).sameOrbit) → Linear o

/-- Chebotarev supply for a power of a lift of the prescription.
The exponent of the Kummer kernel divides n. The residue coordinate
is the surjection onto the local cyclic quotient, in additive notation. -/
structure Supply (n h : ℕ) where
  allowed : (n = 133 ∧ h = 23) ∨ (n = 247 ∧ h = 42)
  Units : Type
  residue : ℕ → Units → ZMod n
  frobenius : ℕ → Prop
  chebotarev : ∀ a : ℕ, n ∣ a → a % 18 = 1 →
    {p | Nat.Prime p ∧ 30 < p ∧ p % n = h ∧ p % 3 = 2 ∧ frobenius p ∧
      ∀ u, 2 * residue p u = 0}.Infinite
variable {k n h : ℕ}

def ray (x : Fin (k+1) → ZMod n) := ∑ i, x i

def fullInertia (k n : ℕ) (q : (Fin (k+1) → ZMod n) → ZMod n) :=
  ∀ (i : Fin (k+1)) (z : ZMod n), ∃ x, q x = z ∧ ∀ j, j ≠ i → x j = 0

def Supply.realizes (a : Supply n h) (f : Marks k) :=
  f.n = n ∧ f.h = h ∧ (∀ i, a.frobenius (f.p i)) ∧
  (∀ u, ray (fun i => a.residue (f.p i) u) = 0) ∧
  fullInertia k n ray ∧ (∀ x : Fin (k+1) → ZMod n, ray (fun i => (h : ZMod n) * x i) = (h : ZMod n) * ray x)
open Finset

/-- Eigenbasis of the normalized cyclic field action on a multiplicity space. -/
structure Action (j : ℕ) where
  dim : ℕ
  eigen : Fin dim → ℂ
  unitary : ∀ t, ‖eigen t‖ = 1
  period : ∀ t, eigen t ^ j = 1
variable {j : ℕ}

def Action.trace (u : Action j) (r : ℕ) : ℝ := ∑ t, (u.eigen t ^ r).re

def Action.fixed (u : Action j) (i : ℕ) : ℕ :=
  (univ.filter fun t => u.eigen t ^ i = 1).card

/-- For each cyclic degree, finite classes factor through the remaining
cyclic quotient. The map from its elements sends zero to the identity.
Real places are recorded by their spherical parameter vectors. -/
structure Tower (n : ℕ) where
  space : ∀ j, Action j
  FinitePlace : ℕ → Type
  RealPlace : ℕ → Type
  Satake : Type
  identity : Satake
  torus : ℕ → ℕ → Satake
  neutral : ∀ j, torus j 0 = identity
  exponent : ∀ j, FinitePlace j → ℕ
  finite : ∀ j, Fin (space j).dim → FinitePlace j → Satake
  spherical : ∀ j, Fin (space j).dim → RealPlace j → Fin 8 → ℝ
  norm : ∀ j, j ∣ n → ∀ x v, finite j x v = torus j ((j * exponent j v) % n)
  realZero : ∀ j, j ∣ n → ∀ x v, spherical j x v = 0
variable {n : ℕ}

def Tower.splitCusp (u : Tower n) :=
  ∃ x : Fin (u.space n).dim, (∀ v, u.finite n x v = u.identity) ∧
    ∀ v, u.spherical n x v = 0
open Finset

/-- Inversions in the cell at one vertex. The common summands in
the two positive-root lists have already been paired. -/
structure Vertex where
  length : ℕ
  integral : ℕ
  fraction : Fin length → ℝ
  opposite : Fin length → ℝ
  complement : ∀ a, fraction a + opposite a = if fraction a = 0 then 0 else 1
  count : (univ.filter fun a => fraction a ≠ 0).card + integral = length
  permuted : ∑ i, fraction i = ∑ i, opposite i
  power : ℝ → ℂ
  neutral : power 0 = 1

def Vertex.ratio (v : Vertex) :=
  v.power ((v.length : ℝ)/2 - ∑ i, v.fraction i - (v.integral : ℝ)/2)

def fiber (a : D) (i : Fin 3) := univ.filter fun d => dot d a = i

/-- Value of the averaged local test after division by the finite cell factor. -/
def vertexMean (v : D → Vertex) (z : ℂ) (a : D) :=
  (∑ d, (v d).ratio * z ^ (dot d a).val) / 9
open Finset

/-- Elliptic classes are represented at alcove vertices. Their orders
divide 60. Powering is recorded on the classes, with exponents mod 60.
Each stable summand has a unique ambient image downstairs. -/
structure Pairing (c : ℕ) where
  vertices : ℕ
  power : ℕ → Fin vertices → Fin vertices
  compose : ∀ r s t, power r (power s t) = power ((r*s)%60) t
  one : ∀ t, power 1 t = t
  systems : ℕ
  terms : ℕ
  image : Fin vertices → Fin terms → Fin systems
  twisted : Fin vertices → Fin terms → ℝ
  ordinary : Fin vertices → Fin terms → ℝ
  test : ∀ t x, twisted t x = ordinary (power c t) x
variable {c n : ℕ}

def Pairing.top (p : Pairing c) := ∑ t, ∑ x, p.twisted t x

def Pairing.bottom (p : Pairing c) :=
  ∑ l, ∑ t, ∑ x, if p.image t x = l then p.ordinary t x else 0

/-- A nonidentity torus image of full trivial-root rank would have
order dividing both the field degree and an alcove mark. -/
structure Toral (n : ℕ) where
  nontrivial : ℝ
  regular : nontrivial ≠ 0 → ∃ r : ℕ, 1 < r ∧ r ∣ n ∧ r ∣ 60

/-- Trivial torus returns. The same Weyl, determinant and translation
weights occur, and at each simple reflection the spherical scalar is -1. -/
structure TrivialReturns where
  size : ℕ
  coeff : Fin size → ℝ
  length : Fin size → ℕ
  scalar : Bool → ∀ t, Fin (length t) → ℝ
  residue : ∀ side t a, scalar side t a = -1

def TrivialReturns.trace (t : TrivialReturns) (s : Bool) :=
  ∑ i, t.coeff i * ∏ a, t.scalar s i a

/-- At a compact character orbit count distinct characters, with repeated
Jacquet weights, then divide by the Weyl order. -/
structure Angular where
  order : ℕ
  positive : 0 < order
  distinct : ℕ
  repeated : ℕ
  orbit : distinct * repeated = order

def Angular.weight (a : Angular) : ℝ := (a.distinct : ℝ) * a.repeated / a.order

/-- Two stabilized expansions at one generator. Lower cusps range over
all preimages, with the prescribed one distinguished. -/
structure Step (u : Tower n) (i j r : ℕ) where
  stable : Pairing (j/i)
  lower : Induced
  upper : Induced
  torus : Bool → Toral n
  trivial : TrivialReturns
  places : ℕ
  tests : Bool → Fin places → Angular
  systems : ℕ
  copies : Fin systems → ℕ
  distinguished : Fin systems
  restriction : copies distinguished = (u.space i).dim
  above : stable.top = (u.space j).trace r * (∏ a, (tests true a).weight) +
    upper.value + (torus true).nontrivial + trivial.trace true
  below : stable.bottom = (∑ l, (copies l : ℝ)) * (∏ a, (tests false a).weight) +
    lower.value + (torus false).nontrivial + trivial.trace false
open Finset
variable {n : ℕ} {u : Tower n}

/-- Proper comparisons for all choices of generator. The fixed
intermediate degree for the r-th power is gcd(j,r). -/
def Steps (u : Tower n) :=
  ∀ j, j ∣ n → ∀ r, ¬ j ∣ r → Step u (Nat.gcd j r) j r
open Finset
variable {k n : ℕ} {m : Labels k → ℕ} {u : Tower n}

/-- First cyclic comparison on the ambient group. Retain all companion
systems, all vertex extensions and all members of the torus orbit. -/
structure First (m : Labels k → ℕ) (u : Tower n) where
  count : ℕ
  companion : Fin count → Labels k → ℕ
  z : ℂ
  primitive : 1 + z + z^2 = 0
  vertex : Fin (k+1) → D → Vertex
  returning : Labels k → ℂ
  action : Action 9
  multiplicity : action.dim = (u.space 1).dim
  transport : (returning 0).re = action.trace 1
  order : ℕ
  positive : 0 < order
  torus : Fin order → ℝ
  bounded : ∀ t, torus t ≤ 1
  other : Induced
  comparison : NormExpansion 1
    (((∑ x, m x : ℕ) + (∑ l, ∑ x, companion l x : ℕ) : ℝ) / 9^(k+1))
      ((∑ b, returning b * ∏ i, vertexMean (vertex i) z (b i)).re +
        (∑ t, torus t) / order / 9 + other.value)

/-- Section 2.1. Arbitrarily many admissible marks and an equivariant
ray sum killing global units, with full inertia in each coordinate. -/
theorem marked_family {n h : ℕ} (a : Supply n h) (k : ℕ) :
    ∃ f : Marks k, a.realizes f := by
  sorry

/-- Theorem 1 for k + 1 marks. The same integer works for all tuples. -/
theorem tenfold_gap {k : ℕ} {m : Labels k → ℕ} {f : Marks k}
    (o : Ordinary m) (c : Comparisons o) (a : Induction f o) :
    ∃ s : ℕ, law m s ∧ (∑ x, m x = 9 ^ k * (1 + 9 * s)) ∧
      ((s = 0 ∧ ∑ x, m x = 9 ^ k) ∨
      (0 < s ∧ 10 * 9 ^ k ≤ ∑ x, m x ∧ ∀ x, 0 < m x)) := by
  sorry

/-- Theorem 2 for both field degrees. The excess is read off at a tuple
whose sum is nonzero. The action at every degree is given in an eigenbasis. -/
theorem splitting_field {k : ℕ} {m : Labels k → ℕ} {f : Marks k}
    (o : Ordinary m) (c : Comparisons o) (a : Induction f o)
    (u : Tower f.n) (b : First m u) (s : Steps u) :
    law m (m sample) ∧
    (∀ i j : ℕ, i ∣ j → j ∣ f.n →
      (u.space i).dim ≤ (u.space j).fixed i ∧ m sample ≤ (u.space i).dim) ∧
    (0 < m sample → u.splitCusp) := by
  sorry
end Multiplicity
