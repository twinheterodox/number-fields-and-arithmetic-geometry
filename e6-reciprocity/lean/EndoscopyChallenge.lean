module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Finset.Sum
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Group.Finset.Pi
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.FieldTheory.AbsoluteGaloisGroup
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.FieldSimp
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.Tactic.NormNum.Prime

set_option maxSynthPendingDepth 3

@[expose] public section
noncomputable section

namespace Endoscopy
open Finset

abbrev Cell := Fin 3

abbrev Square := Cell → Cell → ℕ

def row (m : Square) (i : Cell) : ℤ := ∑ j, (m i j : ℤ)

def oneApart (r : Cell → ℤ) : Prop :=
  ∃ n d : ℤ, (d = 1 ∨ d = -1) ∧
    ((r 0 = n + d ∧ r 1 = n ∧ r 2 = n) ∨
     (r 0 = n ∧ r 1 = n + d ∧ r 2 = n) ∨
     (r 0 = n ∧ r 1 = n ∧ r 2 = n + d))

def invPair (z : ℂ) (i a : Cell) : ℂ :=
  if a = 0 then 1 else if a = 1 then (z^2)^i.val else z^i.val

/-- Projective adelic points, rational points and level. The determinant
takes values in idele classes modulo local cubes, before division by
rational multipliers. The valuation comparison uses all finite places. -/
structure Determinant where
  P : Type
  C : Type
  [gp : Group P]
  [gc : CommGroup C]
  det : P →* C
  rational : P → Prop
  level : P → Prop
  rationalCube : ∀ a b, rational a → level b → det a * det b = 1 → det a = 1
  pos : C → Cell
  mul : ∀ a b, pos (a*b) = pos a + pos b
  left : ∀ a, rational a → pos (det a) = 0
  right : ∀ a, level a → pos (det a) = 0
  /-- Clear valuations by a rational, all units away from 37 by
  local cubes and level, and take the discrete logarithm at 37. -/
  unit37 : C
  generator : pos unit37 = 1
  clear : ∀ p, ∃ a b, rational a ∧ level b ∧
    det a * det p * det b = unit37 ^ (pos (det p)).val
  diagonal : P
  lift : det diagonal = unit37
attribute [instance] Determinant.gp Determinant.gc
namespace Determinant
variable (d : Determinant)

def Identifies : Prop :=
  (∀ x a b, d.rational a → d.level b →
      d.pos (d.det (a*x*b)) = d.pos (d.det x)) ∧
  (∀ x, d.pos (d.det x) = 0 → ∃ a b, d.rational a ∧ d.level b ∧ d.det (a*x*b) = 1) ∧
  (∀ x a b, d.det x = 1 → d.rational a → d.level b → d.det (a*x*b) = 1 →
      d.det a = 1 ∧ d.det b = 1) ∧
  (∀ x, d.pos (d.det (x*d.diagonal)) = d.pos (d.det x) + 1)
end Determinant
open Finset

/-- Simple-root coordinates in the product of the two open chambers. -/
abbrev Lattice := Fin 16 → ℤ

abbrev Test := Lattice → ℂ

structure Frequency where
  val : Test
  unit : val 0 = 1
  shift : ∀ x y, val (x + y) = val x * val y

def Trivial (u : Frequency) : Prop := ∀ x, u.val x = 1
variable {I : Type}
open Finset

structure Cube where
  z : ℂ
  sum : 1 + z + z^2 = 0
  bar : star z = z^2
open Finset

/-- Index zero is the spherical real parameter. Only ordinary primes
and zero are tested. All classes are read after passage to the ambient dual. -/
def outside (q p : ℕ) : Prop := p.Prime ∧ p ≠ 37 ∧ p ≠ q

def ordinary (q s p : ℕ) : Prop := outside q p ∧ p ≠ s

structure Level where
  q : ℕ
  s : ℕ
  G : Type
  target : ℕ → G
namespace Level
variable (D : Level)

def Site := {p : ℕ // p = 0 ∨ ordinary D.q D.s p}

abbrev Line := D.Site → D.G

def prescribed : D.Line := fun p => D.target p.val

def accept (F : Finset D.Site) (x : D.Line) : Prop :=
  ∀ p ∈ F, x p = D.prescribed p

def isolates (F : Finset D.Site) {I : Type} (v : I → D.Line) : Prop :=
  ∀ i, D.accept F (v i) ↔ v i = D.prescribed

/-- One fixed-level list of cuspidal automorphic representations. -/
structure Listing where
  I : Type
  [fin : Fintype I]
  image : I → D.Line
  mult : I → ℕ
attribute [instance] Listing.fin

/-- All four lists must be filtered using the same tests. -/
structure Lists where
  g : D.Listing
  h : D.Listing
  j : D.Listing
  p : D.Listing
variable {D}

def Lists.good (V : D.Lists) (F : Finset D.Site) : Prop :=
  D.isolates F V.g.image ∧ D.isolates F V.h.image ∧
  D.isolates F V.j.image ∧ D.isolates F V.p.image

open Classical in
def Listing.count (V : D.Listing) (typeAt : V.I → ℕ) (i : V.I) : ℕ :=
  if V.image i = D.prescribed then V.mult i * typeAt i else 0

open Classical in
def Listing.trace (V : D.Listing) (F : Finset D.Site) (typeAt : V.I → ℕ)
    (localTest : V.I → Test) (t : Lattice) : ℂ :=
  ∑ i, if D.accept F (V.image i) then (V.mult i : ℂ) * typeAt i * localTest i t else 0
end Level
open Finset

/-- One term per normalized Jacquet constituent with matching angular
character, with repetitions, including the matching chamber in the index. -/
structure Terms where
  n : ℕ
  u : Fin n → Frequency

open Classical in
def Terms.count (v : Terms) : ℕ := #{i | Trivial (v.u i)}

def Terms.trace (v : Terms) (t : Lattice) : ℂ := ∑ i, (v.u i).val t

/-- Increments at the two places are independent. -/
structure Jacquet where
  fixed : Terms
  varying : Terms
  separate : ∀ t, ∃ l r : Lattice,
    (∀ i, (fixed.u i).val l = (fixed.u i).val t ∧ (fixed.u i).val r = 1) ∧
    (∀ i, (varying.u i).val l = 1 ∧ (varying.u i).val r = (varying.u i).val t)
namespace Jacquet
variable (v : Jacquet)

def trace (t : Lattice) : ℂ := v.fixed.trace t * v.varying.trace t

def count : ℕ := v.fixed.count * v.varying.count
end Jacquet
namespace Level
variable {D : Level}

/-- Data on the ambient cuspidal list, including the two specified
irreducible normalized inductions. -/
structure Ambient (V : D.Listing) where
  qtype : Cell → Cell → V.I → ℕ
  jac : V.I → Jacquet
  at37 : V.I → Prop
  atS : V.I → Prop
  support37 : ∀ i, (jac i).fixed.count ≠ 0 → at37 i
  supportS : ∀ i, (jac i).varying.count ≠ 0 → atS i
  geom37 : ∀ i, at37 i → (jac i).fixed.count = 6^3 * 2
  geomS : ∀ i, atS i → (jac i).varying.count = 51840
variable {V : D.Listing}

open Classical in
def Ambient.m (a : Ambient V) (i j : Cell) : ℕ :=
  ∑ k, if a.at37 k ∧ a.atS k then V.count (a.qtype i j) k else 0

def Ambient.trace (a : Ambient V) (F : Finset D.Site) (i j : Cell) : Test :=
  V.trace F (a.qtype i j) fun k => (a.jac k).trace

structure Smaller (V : D.Listing) where
  qtype : Cell → V.I → ℕ
  jac : V.I → Jacquet

def Smaller.trace (a : Smaller V) (F : Finset D.Site) (i : Cell) : Test :=
  V.trace F (a.qtype i) fun k => (a.jac k).trace

def Smaller.Hit (a : Smaller V) (k : V.I) : Prop :=
  V.image k = D.prescribed ∧ (∃ i, a.qtype i k ≠ 0) ∧ (a.jac k).count ≠ 0
end Level
open Finset
namespace Level
variable {D : Level} {V : D.Listing}

structure LinearSource (p : Smaller V) where
  predicted : V.I
  image : V.image predicted = D.prescribed
  one : V.mult predicted = 1
  types : ∀ j, p.qtype j predicted = 1
  at37 : (p.jac predicted).fixed.count = 144 * 3
  atS : (p.jac predicted).varying.count = 240 * (6^3)
variable {A : D.Lists}

structure Traces (A : D.Lists) where
  u : Cube
  g : Ambient A.g
  h : Smaller A.h
  j : Smaller A.j
  p : Smaller A.p

def Traces.Forces (d : Traces A) : Prop :=
  oneApart (row d.g.m) ∧ (∑ i, row d.g.m i) % 3 ≠ 0 ∧
  (∃ k, d.h.Hit k) ∧ (∃ k, d.j.Hit k)
end Level
open Finset

/-- At good places over M the projective ratios are detected by
raising the ambient class to the residue degree. The degree indices
over K and M allow isobaric summands with repetitions. -/
structure Tower (n : ℕ) where
  B : Type
  small : Fin n → ℕ
  constituents : Fin n → B
  dim : B → ℕ
  Γ : Type
  G : Type
  U : Type
  [gg : Group Γ]
  [cg : Group G]
  [cu : Group U]
  rep : Γ →* G
  embed : U →* G
  inj : Function.Injective embed
  frob : ℕ → Γ
  degree : ℕ → ℕ
  residue : ∀ v, frob v ^ degree v = 1
  satake : ℕ → U
  compare : ∀ v, ∃ g, g * embed (satake v) = rep (frob v) * g
  value : B → ℕ → ℕ → ℂ
  restriction : ∀ v, satake v ^ degree v = 1 →
    ∃ a, ∀ i k, value (constituents i) v k = a

  pole : B → ℕ
  rankin : ∀ i, pole (constituents i) = 1
  euler : ∀ i, (∀ v j k, value (constituents i) v j = value (constituents i) v k) → pole (constituents i) = dim (constituents i)^2
  unique : ∀ i j, dim (constituents i) = 1 → dim (constituents j) = 1 →
    (∀ v, value (constituents i) v 0 = value (constituents j) v 0) → constituents i = constituents j
  cyclic : ∀ i, small i = 1 ∨ 1 < dim (constituents i) ∨ ∃ j, constituents j ≠ constituents i
attribute [instance] Tower.gg Tower.cg Tower.cu

def Tower.characters {n : ℕ} (b : Tower n) : Prop :=
  (∀ i, b.small i = 1) ∧ (∀ i j, b.constituents i = b.constituents j)

/-- X is the Hecke character group of K. Y is the Hecke character
group of the ground field. The two lists are indexed by the same
inertial labelling after transport of the linear type. -/
structure Ratios (n m : ℕ) where
  X : Type
  Y : Type
  M : Type
  T : Type
  [cx : CommGroup X]
  [cy : CommGroup Y]
  [cm : CommGroup M]
  [ct : CommGroup T]
  res : X →* M
  inertia : X →* T
  action : X →* X
  bc : Y →* X
  exponent : ∀ a, res a = 1 → a^m = 1
  generator : ∀ a, res a = 1 → inertia a = 1 → a = 1
  descend : ∀ a, action a = a → ∃ b, bc b = a
  x : Fin n → X
  y : Fin n → X
  predict : ∀ i j, res (y i) = res (y j)
  q : ℕ
  large : 37 < q
  green : Prop
  regular : ¬green → 2*n*(q^n-1) ≤ 4*n^2*(q^(n/3)-1)
  localType : green → ∀ i j, inertia (x i / x j) = inertia (y i / y j)
  sx : Equiv.Perm (Fin n)
  sy : Equiv.Perm (Fin n)
  ax : ∀ i, action (x i) = x (sx i)
  ay : ∀ i, action (y i) = y (sy i)
attribute [instance] Ratios.cx Ratios.cy Ratios.cm Ratios.ct

structure Linear (n m : ℕ) where
  b : Tower n
  r : Ratios n m
  matchM : b.characters → ∀ i j, r.res (r.x i) = r.res (r.x j)
  twist : r.Y → Prop
  fibre : ∀ b, (∀ i, r.x i = r.bc b * r.y i) →
    ∃ c, r.bc c = 1 ∧ twist (b*c)
open Finset

def Allowed (m : ℕ) : Prop := m = 19*13 ∨ m = 19*691
namespace Level
variable {D : Level} {A : D.Lists} {m : ℕ}

def relevant {V : D.Listing} (v : Smaller V) (k : V.I) : Prop :=
  V.image k = D.prescribed ∧ ∃ i, v.qtype i k ≠ 0

/-- The tame ray group at 37 is cyclic of order 36.
A character through K vanishes on its subgroup generated by 9. -/
structure Projective (v : Traces A) (b : LinearSource v.p) (k : A.p.I) (m : ℕ) where
  lin : Linear 9 m
  inertia : ℕ → lin.r.Y →* lin.r.T
  central : ∀ c, lin.twist c → c^9 = 1
  spherical : ∀ c, lin.twist c → ∀ p, ordinary D.q D.s p → inertia p c = 1
  cube : ∀ p, p = D.q ∨ p = D.s → ∀ c, (inertia p c)^3 = 1 → inertia p c = 1
  ray : ∀ c : lin.r.Y, c^9 = 1 → (∀ p, p.Prime → p ≠ 37 → inertia p c = 1) →
    inertia 37 c ^ 9 = 1 → lin.r.bc c = 1
  induction : ∀ c, lin.twist c → lin.r.bc c = 1 → k = b.predicted

/-- After absorption using det = t^3, the central character
descends via the abelianization of the ray extension. -/
structure Residual (m : ℕ) (kernel : Prop) where
  lin : Linear 9 m
  chi : lin.r.Y
  ord : orderOf chi = 9
  K : lin.r.bc chi = 1
  eta : lin.r.Y → lin.r.Y
  central : ∀ c, lin.twist c → eta c ^ 3 = 1
  split : ℕ → Prop
  atPrime : ℕ → lin.r.Y →* lin.r.T
  centre : ∀ c, lin.twist c → ∀ v, split v → atPrime v (eta c) = 1
  chebotarev : ∀ a, (a : lin.r.Y)^3 = 1 → (∀ v, split v → atPrime v a = 1) →
    ∃ i : ℕ, a = chi^i
  induction : ∀ c, lin.twist c → ∀ b, lin.r.bc b = 1 → eta c = b^3 → kernel
end Level
open Finset

/-- Matrix coefficients of the local actions on a cuspidal basis.
R sends a basis vector to the next transport. -/
structure Action (h p : Test) where
  d : ℕ
  E : Type
  r : E → E
  b : Cell → Fin d → E
  shift : ∀ i : Cell, i.val < 2 → ∀ k, b (i+1) k = r (b i k)
  op : Lattice → E → E
  coef : E → E → ℂ
  isometry : ∀ x y, coef (r x) (r y) = coef x y
  commute : ∀ t x, op t (r x) = r (op t x)
  full : ∀ t ≥ (1 : Lattice), p t = ∑ i, ∑ k, coef (op t (b i k)) (b i k)
  smaller : ∀ t ≥ (1 : Lattice), h t = ∑ k, coef (op t (b 0 k)) (b 0 k)
open Finset

/-- One chamber with its own half length, not the one on G.
Volumes relative to that of the pro-unipotent Iwahori. -/
structure Tube where
  k : ℕ
  large : 1 < k
  a : ℕ
  volume : ℕ
  index : ℕ
  jacobian : volume = k^(2*a)
  iwahori : index = (k^a)^2
  covers : Prop
  openComplement : ¬covers → volume < index
  angular : ℂ
  raw : ℂ
  transporter : covers → raw = ((k : ℂ)^a)⁻¹ * angular
  coinv : ℂ
  jacquet : ℂ
  modulus : jacquet = (k : ℂ)^a * coinv
  avg : ℂ
  /-- The trace on the kernel of passage to coinvariants, and
  the trace on the cokernel in the fixed angular component. -/
  kernel : ℂ
  cokernel : ℂ
  exactTrace : avg + cokernel = coinv + kernel
  /-- The angular kernel and cokernel over the complex numbers.
  Nonzero trace would give a nonzero eigenvalue in finite dimension. -/
  defect : Bool → Type
  zero : ∀ b, defect b
  action : ∀ b, defect b → defect b
  eigen : ∀ b, (if b then kernel else cokernel) ≠ 0 →
    ∃ x, ∀ n : ℕ, (action b)^[n] x ≠ zero b
  /-- On the kernel use contraction on a finite sum of differences.
  On the cokernel use a smooth lift fixed by the opposite radical
  after sufficiently many translations. -/
  differences : ∀ x, ∃ n : ℕ, (action true)^[n] x = zero true
  smooth : ∀ x, ∃ n : ℕ, (action false)^[n] x = zero false

def Tube.matches (v : Tube) : Prop :=
  v.covers ∧ (v.k : ℂ)^v.a * v.raw = v.angular ∧
    ((v.k : ℂ)^v.a)⁻¹ * v.index * v.avg = v.jacquet

/-- Unaveraged ordinary stabilization at spectral norm zero.
Terms indexed by the transported defining element, or its
restriction to the group of adjoint translates. -/
structure Arthur (u : Cube) (g : Cell → Cell → Test) (x : Cell → Test) where
  localData : Lattice → ℕ → Tube
  major : Cell → Cell → Test
  minor : Cell → Test
  phase : ℂ
  unit : phase * star phase = 1
  centres : ℕ × ℕ
  orders : centres = (1,3)
  outer : ℕ
  connected : outer = 1
  transfer : ∀ t ≥ (1 : Lattice), (∀ k, (localData t k).matches) →
    major 1 0 t = (centres.1 : ℂ) / (centres.2 * (outer : ℂ)) * (phase * minor 0 t)
  leviG : Cell → Cell → Test
  leviX : Cell → Test
  parabolic : Cell → Cell → Prop
  induced : ∀ i j, ¬parabolic i j
  vanishG : ∀ i j t, leviG i j t ≠ 0 → parabolic i j
  vanishX : ∀ j t, leviX j t ≠ 0 → ∃ i, parabolic i j
  kvG : ∀ t ≥ (1 : Lattice), (∀ k, (localData t k).matches) → ∀ i j,
    g i j t + leviG i j t = ∑ a, ∑ b, invPair u.z i a * invPair u.z j b * major a b t
  kvX : ∀ t ≥ (1 : Lattice), (∀ k, (localData t k).matches) → ∀ j,
    x j t + leviX j t = ∑ k, invPair u.z j k * minor k t
end Endoscopy

namespace Endoscopy.Level
open Finset

/-- The common input at one choice of the arithmetic data. No
uniqueness condition on the linear list or equality of sector traces. -/
structure Comparison {D : Level} {A : D.Lists} (d : Traces A) (m : ℕ) where
  b : LinearSource d.p
  projective : ∀ k, relevant d.p k → Projective d b k m
  kernel : A.h.I → Prop
  residual : ∀ k, relevant d.h k → Residual m (kernel k)
  det : Determinant
  action : det.Identifies → (∀ k, relevant d.h k → kernel k) →
    ∀ F, A.good F → ∀ i, Action (d.h.trace F i) (d.p.trace F i)
  rows : ∀ F, A.good F → Arthur d.u (d.g.trace F) (d.h.trace F)
  cols : ∀ F, A.good F → Arthur d.u (fun i j => d.g.trace F j i) (d.j.trace F)
end Endoscopy.Level

namespace Endoscopy

abbrev GQ := AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ

/-- Image of the units of the real nonic field in the residue groups. -/
structure Arithmetic where
  inert : ℕ → Prop
  U : Type
  X : ℕ → Type
  [group : ∀ q, CommGroup (X q)]
  bar : ∀ q, U → X q
attribute [instance] Arithmetic.group
namespace Arithmetic
variable (a : Arithmetic)

def powers (q d : ℕ) : Prop := ∀ u, ∃ y : a.X q, a.bar q u = y^d

def base (q : ℕ) : Prop :=
  37 < q ∧ q.Prime ∧ a.inert q ∧ q % 3 = 2 ∧ q % 19 = 4

def good (q : ℕ) : Prop := a.base q ∧ q % 13 = 3 ∧ a.powers q 247

def usePrime (q l : ℕ) : Prop :=
  (l = 13 ∧ a.good q) ∨
    (l = 691 ∧ q = 4583 ∧ a.base q ∧ q % 691 = 437 ∧ a.powers q 19)

structure Examples where
  big : a.base 647429
  units : a.powers 647429 247
  small : a.base 4583
  partialUnits : a.powers 4583 19

structure Kummer where
  L : Type
  B : Type
  [gl : Group L]
  [gb : Group B]
  res : L →* B
  sigma : L
  cyc : orderOf (res sigma) = 18
  exp : ∀ x, res x = 1 → x^247 = 1
  frob : ℕ → L
  chebotarev : ∀ x, {q | frob q = x ∧ 37 < q ∧ Nat.Prime q}.Infinite
  cyclotomic : ∀ q, 37 < q → q.Prime → res (frob q) = res sigma →
    a.inert q ∧ q % 3 = 2 ∧ q % 19 = 4 ∧ q % 13 = 3
  norm : ∀ q, a.base q → frob q ^ 18 = 1 →
    ∀ u, ∃ y : a.X q, (a.bar q u)^2 = y^247
attribute [instance] Kummer.gl Kummer.gb
end Arithmetic

/-- Normal forms from the ray exact sequence, before proving
that the chosen lift has order nine. -/
structure Ray (q : ℕ) where
  Γ : Type
  E : Type
  [cg : Group Γ]
  [ce : Group E]
  gal : GQ →* Γ
  onto : Function.Surjective gal
  frob : ℕ → GQ
  inertia : ℕ → Set GQ
  localLaw : ∀ p, (∃ g ∈ inertia p, gal g ≠ 1) ↔ p = q ∨ p = 37
  u : Γ
  w : Γ
  kernel : u^19 = 1
  quotient : ∃ i : ℕ, w^9 = u^i
  move : w * u = u^4 * w
  forms : (Fin 19 × Fin 9) ≃ Γ
  expansion : ∀ a i, forms (a,i) = u^a.val * w^i.val
  project : Γ →* E
  root : project u ≠ 1
  torus : Set E
  regular : ∀ x, x * project u = project u * x → x ∈ torus
  torsion : {x ∈ torus | x^3 = 1}.Finite
  phi : ∀ x ∈ torus, x * (project w^3 * x * (project w^3)⁻¹) *
    (project w^6 * x * (project w^6)⁻¹) = 1
attribute [instance] Ray.cg Ray.ce
namespace Ray
variable {q : ℕ} (r : Ray q)

def r6 := r.project.comp r.gal

def centralizer : Set r.E :=
  {x | ∀ g, x * r.r6 g = r.r6 g * x}

def Image : Prop :=
  r.w^9 = 1 ∧ Function.Injective r.project ∧ (Set.range r.r6).ncard = 171 ∧
    r.centralizer.Finite ∧
    ∀ p, (∃ g ∈ r.inertia p, r.r6 g ≠ 1) ↔ p = q ∨ p = 37
end Ray
open Finset

/-- X is the group of generators in additive notation, with σ
the arithmetic Frobenius on the nonic field. -/
structure Symbols (l : ℕ) where
  X : Type
  [gx : AddCommGroup X]
  σ : X →+ X
  cycle : ∀ x, σ^[9] x = x
  unit : X → Prop
  invariant : ∀ x, unit x → unit (σ x)
  h : ZMod l
  order : h^3 = 1
  large : 7 < l
  L : X →+ ZMod l
  eig : ∀ x, L (σ x) = h * L x
attribute [instance] Symbols.gx
namespace Symbols
variable {l : ℕ} [Fact l.Prime] (b : Symbols l)

def mix (v : Fin 9 → ZMod l) : ZMod l := ∑ i, (b.h⁻¹)^i.val * v i

def character (s : b.X →+ ZMod l) : b.X →+ ZMod l where
  toFun x := b.L x + b.mix (fun i => s (b.σ^[i.val] x))
  map_zero' := by simp [mix]
  map_add' x y := by
    have hi (n : ℕ) : b.σ^[n] (x+y) = b.σ^[n] x + b.σ^[n] y := by
      induction n with
      | zero => rfl
      | succ n ih => simp only [Function.iterate_succ_apply',ih,map_add]
    simp only [map_add,mix,hi,mul_add,sum_add_distrib]
    exact add_add_add_comm _ _ _ _
end Symbols
open Finset

/-- One distinguished prime ideal per orbit. Offsets are the
prescribed symbols of unit multiples of the other generators. -/
structure Orbits (q l : ℕ) (F : Finset ℕ) (split : ℕ → Prop) where
  b : Symbols l
  x : ℕ → b.X
  residueSymbol : ℕ → (b.X →+ ZMod l) → Prop
  short : ℕ → Bool
  offset : ℕ → Fin 9 → ZMod l

def signal {l : ℕ} (s : Bool) (i : Fin 9) : ZMod l :=
  if i.val = 0 ∨ (s ∧ (i.val = 3 ∨ i.val = 6)) then 1 else 0
namespace Orbits
variable {q l : ℕ} {F : Finset ℕ} {split : ℕ → Prop}
variable (o : Orbits q l F split)

/-- A point in the Kummer family. The two CRT comparisons are on
single residue coordinates with all others trivial. -/
structure Point where
  s : ℕ
  large : 37 < s
  prime : s.Prime
  avoid : s ∉ F
  diff : s ≠ q
  mod3 : s % 3 = 2
  cyclo : s % l = 1
  symbol : o.b.X →+ ZMod l
  residue : o.residueSymbol s symbol
  inertiaQ : ZMod l → o.b.X
  atQ : ∀ a, o.b.L (inertiaQ a) = a ∧ ∀ i : Fin 9, symbol (o.b.σ^[i.val] (inertiaQ a)) = 0
  inertiaS : Fin 9 → ZMod l → o.b.X
  atS : ∀ i a, o.b.L (inertiaS i a) = 0 ∧ ∀ j : Fin 9,
    symbol (o.b.σ^[j.val] (inertiaS i a)) = if j = i then a else 0
variable [Fact l.Prime]

/-- Restrictions from the compositum over K(μₗ). The Kummer
pairing supplies values on units and free generators. The other
restriction concerns the fixed field and the cube roots of unity. -/
structure Extension (splits : ℕ → Prop) where
  G : Type
  A : Type
  B : Type
  [gg : Group G]
  [ga : Group A]
  [gb : Group B]
  kum : G →* A
  aux : G →* B
  exponent : ∀ x, x^l = (1 : A)
  degree : ∀ x, x^38 = (1 : B)
  sign : G
  involution : (aux sign)^2 = 1
  eval : A → o.b.X → ZMod l
  independent : ∀ t : ℕ → ZMod l, ∃ x,
    (∀ u, o.b.unit u → eval (kum x) u = -o.b.L u / 9) ∧
    ∀ p ∈ F, split p → ∀ i : Fin 9,
      eval (kum x) (o.b.σ^[i.val] (o.x p)) = o.offset p i + signal (o.short p) i * t p
  chebotarev : ∀ g, aux g = aux sign → ∃ z : o.Point, splits z.s ∧
    (∀ u, o.b.unit u → z.symbol u = eval (kum g) u) ∧
    ∀ p ∈ F, split p → ∀ i : Fin 9,
      z.symbol (o.b.σ^[i.val] (o.x p)) = eval (kum g) (o.b.σ^[i.val] (o.x p))
attribute [instance] Extension.gg Extension.ga Extension.gb

def Suitable (z : o.Point) : Prop :=
  let c := o.b.character z.symbol
  (∀ x, o.b.unit x → c x = 0) ∧ (∀ x, c (o.b.σ x) = o.b.h * c x) ∧
  (∀ a, -c (z.inertiaQ a) = -a) ∧
  (∀ i, Function.Surjective fun a => c (z.inertiaS i a)) ∧
  (∀ p ∈ F, split p → ∀ j : ℕ, c (o.b.σ^[j] (o.x p)) ≠ 0)
end Orbits

/-- Root exponents on the auxiliary cyclic group, with the common
nonzero factor removed. The first two are the ordered simple roots. -/
def residue (l h : ℕ) (i : Fin 13) : ℕ :=
  let t := i.val
  let a := if t < 6 then 3 else if t < 12 then l+1-h else 0
  let v := (a * h^(t%3))%l
  if t%6 < 3 then v else (l-v)%l

/-- A torus representative for each class. The competing representative
is oriented by the Weyl group of A₂ on the projective factor. -/
structure Pair (C : Type) where
  W : Type
  R : Type
  T : Type
  [gw : Group W]
  [roots : MulAction W R]
  [torus : MulAction W T]
  a : R
  b : R
  adj : R → R → Prop
  simple : adj a b
  orth : ∀ w : W, ∀ i j, adj i j → adj (w • i) (w • j)
  value : T → R → ℂ
  equiv : ∀ w : W, ∀ t r, value (w • t) (w • r) = value t r
  proj : T → C
  plane : ∀ w : W, w • a = a → w • b = b → ∀ t, proj (w • t) = proj t
  x : T
  y : T
attribute [instance] Pair.gw Pair.roots Pair.torus
namespace Pair
variable {C : Type} (p : Pair C)

def ambient : Prop := ∃ w : p.W, w • p.y = p.x

def oriented : Prop :=
  p.value p.y p.a = p.value p.x p.a ∧ p.value p.y p.b = p.value p.x p.b

def transitive : Prop :=
  ∀ i j, p.adj i j → p.value p.x i = p.value p.x p.a → p.value p.x j = p.value p.x p.b →
    ∃ w : p.W, w • p.x = p.x ∧ w • i = p.a ∧ w • j = p.b

structure Auxiliary (l : ℕ) where
  h : ℕ
  good : (l = 13 ∧ h = 3) ∨ (l = 691 ∧ h = 437)
  index : p.R → Fin 13
  first : index p.a = 0
  second : index p.b = 1
  uniqueA : ∀ i, index i = 0 → i = p.a
  uniqueB : ∀ i, index i = 1 → i = p.b
  scale : ZMod l
  power : ∀ i j, p.value p.x i = p.value p.x j →
    scale ≠ 0 → residue l h (index i) = residue l h (index j)

/-- Coordinates in the three A₂ triangles of the label-three roots
of E₆. The small component has no adjacent pair of this label. -/
structure Nine where
  coord : p.R → Cell → Cell
  large : p.R → Prop
  both : p.value p.x p.a = p.value p.x p.b
  partition : ∀ i j, p.adj i j → p.value p.x i = p.value p.x p.a →
    p.value p.x j = p.value p.x p.a →
    large i ∧ large j ∧ ∀ k, coord i k ≠ coord j k
  triangles : ∀ σ : Cell → Equiv.Perm Cell, ∃ w : p.W, w • p.x = p.x ∧
    ∀ i j, large i → large j → (∀ k, σ k (coord i k) = coord j k) → w • i = j
end Pair

/-- Connecting homomorphism on the split central quotient.
Clear valuations, ordinary units and the remaining unit at 37. -/
structure Cover where
  J : Type
  U : Type
  lift : Type
  [gj : Group J]
  [gu : CommGroup U]
  δ : J →* U
  π : lift → J
  exactness : ∀ x, δ x = 1 → ∃ y, π y = x
  f : J → ℂ
  nonzero : ∃ j, f j ≠ 0
  units : U → Prop
  at37 : U → Prop
  S : Set J
  finite : S.Finite
  valuations : ∀ j, ∃ a, f (a*j) = f j ∧ units (δ (a*j))
  ordinary : ∀ j, units (δ j) → ∃ b, f (j*b) = f j ∧ at37 (δ (j*b))
  exceptional : ∀ x, at37 x → ∃ c ∈ S, δ c = x
attribute [instance] Cover.gj Cover.gu
namespace Ray
variable {q : ℕ} (r : Ray q)

def split (p : ℕ) : Prop := 3 ∣ (r.forms.symm (r.gal (r.frob p))).2.val

def target (p : ℕ) : ConjClasses r.E := ConjClasses.mk (r.r6 (r.frob p))

/-- The spectrum of split simply connected E₆.
The compact condition at 37 and q is fixed before varying s. -/
structure Spectrum where
  cusp : Type
  compact : cusp → Prop
  zero : cusp → Prop
  spherical : cusp → ℕ → Prop
  satake : cusp → ℕ → ConjClasses r.E
  finite : {i | compact i ∧ zero i ∧ ∀ p, outside q p → spherical i p}.Finite
variable {r}

def Spectrum.fixed (v : Spectrum r) (i : v.cusp) : Prop :=
  v.compact i ∧ v.zero i ∧ ∀ p, outside q p → v.spherical i p

def Spectrum.Matches (v : Spectrum r) : Prop :=
  ∃ i, v.fixed i ∧ ∀ p, outside q p → v.satake i p = r.target p
end Ray
end Endoscopy

namespace Endoscopy.Ray
variable {q l : ℕ} {r : Ray q} {F : Finset ℕ}
  {o : Orbits q l F r.split} {z : o.Point} {v : r.Spectrum} [Fact l.Prime]

/-- A restricted constituent before removal of the varying prime.
The angular data there come from the selected Jacquet character.
The spherical line at s is not presupposed. -/
structure Constituent (v : r.Spectrum) (z : o.Point) where
  i : v.cusp
  compact : v.compact i
  zero : v.zero i
  ordinary : ∀ p, Endoscopy.ordinary q z.s p → v.spherical i p
  lin : Linear 3 (19*l)
  pair : ℕ → Pair (ConjClasses r.E)
  satake : ∀ p, Endoscopy.ordinary q z.s p → v.satake i p = (pair p).proj (pair p).y
  expected : ∀ p, Endoscopy.ordinary q z.s p → (pair p).proj (pair p).x = r.target p
  angular : (pair z.s).proj (pair z.s).x = ConjClasses.mk 1
  untwist : ∀ c, lin.twist c → ∀ p, p ∈ F ∨ p = z.s → (pair p).oriented
  atS : (pair z.s).Auxiliary l
  generator : atS.scale ≠ 0
  uniformizer : ConjClasses r.E
  subquotient : ConjClasses r.E → ConjClasses r.E → Prop
  flag : subquotient ((pair z.s).proj (pair z.s).y) uniformizer
  weyl : Type
  reflection : weyl → Prop
  trivial : ∀ w, reflection w
  irreducible : Prop
  keys : (∀ w, reflection w) → irreducible
  principal : irreducible → subquotient (ConjClasses.mk 1) (ConjClasses.mk 1) →
    v.spherical i z.s
  aux : ∀ p ∈ F, r.split p → (pair p).Auxiliary l
  residue : ∀ p, ∀ h : p ∈ F, ∀ e : r.split p,
    ∃ j : ℕ, ∃ n : ℕ, (n = 1 ∨ n = 3) ∧
      o.b.character z.symbol (o.b.σ^[j] (o.x p)) = n * (aux p h e).scale
  nine : ∀ p ∈ F, ¬r.split p → (pair p).Nine

/-- Pullback on a nonzero value and passage to an irreducible
constituent, with the flag comparisons at the two sorts of places. -/
structure Pullback {D : Level} {A : D.Lists} (d : Level.Traces A) (k : A.j.I)
    (v : r.Spectrum) (z : o.Point) where
  cover : Cover
  select : ∀ c ∈ cover.S, ∀ y, cover.f (cover.π y * c) ≠ 0 →
    ∃ b : Constituent v z,
      (A.j.image k = D.prescribed → ∀ p ∈ F, (b.pair p).ambient) ∧
      ((∃ j, Trivial ((d.j.jac k).varying.u j)) → (b.pair z.s).ambient ∧ b.uniformizer = ConjClasses.mk 1)
end Endoscopy.Ray

namespace Endoscopy
open Finset

/-- Exponent tables in the two residue fields, in the order of the
nine-cycle. Root labels are additive on inertia. -/
def exponents (l h : ℕ) (i : Fin 9) : ℕ := h^i.val % l

def diagonal (l h : ℕ) : Prop :=
  (∑ i, exponents l h i) % l = 0 ∧
    ∀ i j, exponents l h i = exponents l h j ↔ i.val % 3 = j.val % 3

structure Monomial (D : Level) (l : ℕ) where
  h : ℕ
  pair : (l = 13 ∧ h = 3) ∨ (l = 691 ∧ h = 437)
  q19 : D.q % 19 = 4
  other : D.q % l = h
  frob : ℕ → GQ
  target : Fin 19 → Fin l → Fin 9 → D.G
  power : GQ → Fin 19 × Fin l × Fin 9
  unram : ∀ p, ordinary D.q D.s p →
    D.target p = target (power (frob p)).1 (power (frob p)).2.1 (power (frob p)).2.2
  Root : Type
  small : Root → Prop
  large : Root → Prop
  disjoint : ∀ i, small i → ¬large i
  label : Root → ZMod 19 × ZMod l
  on19 : ∀ i, (label i).1 = 0 → small i
  onL : ∀ i, (label i).2 = 0 → large i
namespace Monomial
variable {D : Level} {l : ℕ} (f : Monomial D l)

def Ready : Prop :=
  (∑ i, exponents 19 (D.q % 19) i) % 19 = 0 ∧
    Function.Injective (exponents 19 (D.q % 19)) ∧ diagonal l (D.q % l) ∧
    ∀ r, f.label r ≠ (0,0)
end Monomial
end Endoscopy

namespace Endoscopy.Ray
variable {q l : ℕ} {r : Ray q} {F : Finset ℕ}
  {o : Orbits q l F r.split} {z : o.Point} {v : r.Spectrum} [Fact l.Prime]

structure System (v : r.Spectrum) (z : o.Point) where
  D : Level
  fixed : D.q = q
  varying : D.s = z.s
  lists : D.Lists
  d : Level.Traces lists
  table : Monomial D l
  compat : table.frob = r.frob
  sigma : ∀ p, Endoscopy.ordinary q z.s p →
    (table.power (r.frob p)).2.2 = (r.forms.symm (r.gal (r.frob p))).2
  fixedPart : ∀ p, Endoscopy.ordinary q z.s p →
    (table.power (r.frob p)).1 = (r.forms.symm (r.gal (r.frob p))).1
  compare : table.Ready → Level.Comparison d (19*l)
  pull : ∀ k, Level.relevant d.j k → Pullback d k v z

/-- The same arithmetic quotient and the same spectrum for all
finite sets of primes. The Kummer inputs precede selection of s. -/
structure Variation (v : r.Spectrum) (l : ℕ) [Fact l.Prime] where
  orbits : ∀ F : Finset ℕ, (∀ p ∈ F, outside q p) → Orbits q l F r.split
  eigen : ∀ F good, (orbits F good).b.h = (q : ZMod l)
  kumm : ∀ F good, (orbits F good).Extension (fun s => r.gal (r.frob s) = 1)
  realization : ∀ F good, ∀ z : (orbits F good).Point,
    r.Image → r.gal (r.frob z.s) = 1 → (orbits F good).Suitable z → System v z
end Endoscopy.Ray

namespace Endoscopy.Arithmetic

/-- Class field, root datum and automorphic inputs, for a fixed
surjection on the nonic ray group for each admissible q. -/
structure Realization (a : Arithmetic) where
  ray : ∀ q, a.base q → a.powers q 19 → Ray q
  spectrum : ∀ q h u, (ray q h u).Spectrum
  variation : ∀ q l, ∀ [Fact (Nat.Prime l)], a.usePrime q l →
    ∀ h u, Ray.Variation (spectrum q h u) l

def Realization.Result {a : Arithmetic} (v : a.Realization) (q : ℕ) : Prop :=
  ∃ h u, (v.ray q h u).Image ∧ (v.spectrum q h u).Matches
end Endoscopy.Arithmetic

namespace Endoscopy

/-- Theorem 1. The nine integer multiplicities have the prescribed row
totals. Each smaller group has a cusp meeting all the tests at once. -/
theorem endoscopic_nonvanishing {D : Level} {A : D.Lists} {d : Level.Traces A}
    {l : ℕ} (f : Monomial D l) (input : f.Ready → Level.Comparison d (19*l)) :
    d.Forces := by
  sorry

/-- Theorem 2. Ellipticity, exact image and ramification, and one
cuspidal representation for the entire list of unramified primes. -/
theorem reciprocity {a : Arithmetic} (v : a.Realization) (k : a.Kummer) (e : a.Examples) :
    v.Result 647429 ∧ v.Result 4583 ∧ {q | a.good q ∧ v.Result q}.Infinite := by
  sorry
end Endoscopy
