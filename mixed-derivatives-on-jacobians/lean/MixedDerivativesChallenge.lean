module
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Ring.Divisibility.Basic
public import Mathlib.Data.Nat.Multiplicity
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace MixedDerivatives
open Finset

def Step {A : Type} [CommRing A] (p q b : ℕ) (D u : A) : Prop :=
  ∃ V : A, D^q = (p:A)^b * u * D + (p:A)^(b+1) * V

def Short {A : Type} [CommRing A] (p l : ℕ) (D : ℕ → A) (H : ℕ → ℕ) : Prop :=
  ∀ j < l, ∃ U : A, D j ^ p = (H j : A) * D (j+1) + (p:A) * U

def Long {A : Type} [CommRing A] (p l : ℕ) (D : ℕ → A) (v : ℕ) : Prop :=
  ∃ V : A, D l ^ (p^2) = (p:A)^p * ((v:A)*D 0 + (p:A) * V)

def multiplier (p l : ℕ) (H : ℕ → ℕ) (v : ℕ) : ZMod p :=
  (v:ZMod p) * ∏ j ∈ range l, (H j : ZMod p)

def cost (p : ℕ) (s : Finset ℕ) (k : ℕ → ℕ) : ℕ :=
  ∑ i ∈ s, k i * p^(i+1)

def orders {A : Type} [CommRing A] (D : ℕ → A) (s : Finset ℕ) (n : ℕ → ℕ) : A :=
  ∏ i ∈ s, D i ^ n i

def shifts (p l : ℕ) (n k : ℕ → ℕ) (i : ℕ) : ℕ :=
  n i + k i * (p^(l+2)-1)

def Exact {R : Type} [CommRing R] (p b : ℕ) (x : R) : Prop :=
  (p:R)^b ∣ x ∧ ¬(p:R)^(b+1) ∣ x

def CartierData {A R : Type} [CommRing A] [CommRing R] {K : Type} [Field K]
    (p l : ℕ) (D : ℕ → A) (H : ℕ → ℕ) (T : ℕ → A →+ R) (ρ : R →+* K) (d : K) : Prop :=
  (∀ i < l, ∀ X : A,
    ρ (T i (D i ^ (p-1) * (D (i+1)*X))) = (H i : K) * ρ (T (i+1) (D (i+1)*X))) ∧
  ρ (T l (D l ^ (p-1))) = -d * (H l : K)

def coeff (p N i j : ℕ) : ZMod p :=
  let m := (p-1)/2
  let t := (p*j-i)/N
  if i ≤ p*j ∧ N ∣ p*j-i ∧ t ≤ m then (-1)^(m-t) * (m.choose t : ZMod p) else 0

def doublingWeights (p l i : ℕ) : ℕ :=
  (coeff p (2^(l+2)-1) (2^(i+1)) (2^i)).val

theorem coeff_unit (p N i j : ℕ) (hp : p.Prime) (h : N < p) (hi : i < N)
    (hj : 1 ≤ j) (hg : 2*j < N) (he : i ≡ p*j [MOD N]) :
    coeff p N i j ≠ 0 := by
  sorry

theorem doubling (p h j : ℕ) (hh : 2 ≤ h) (hp : p.Prime)
    (hn : 2^(h+1)-1 < p) (he : p ≡ 2 [MOD 2^(h+1)-1]) (hj : j < h) :
    coeff p (2^(h+1)-1) (2^(j+1)) (2^j) ≠ 0 := by
  sorry

theorem lower {A : Type} [CommRing A] (p R b q : ℕ) (D u : A) (hr : 2 ≤ R)
    (hb : 0 < b) (hq : q = R*b) (hd : (p:A) ∣ D^R) (hs : Step p q b D u)
    (n c : ℕ) (h : c*(q-1) < b*n) : (p:A)^c ∣ D^n := by
  sorry

theorem iterate {A : Type} [CommRing A] (p R b q : ℕ) (D u : A) (hr : 2 ≤ R)
    (hb : 0 < b) (hq : q = R*b) (hd : (p:A) ∣ D^R) (hs : Step p q b D u)
    (n k : ℕ) (hn : 2 ≤ n) :
    ∃ W : A, D^(n + k*(q-1)) = (p:A)^(k*b) * (u^k * D^n + p * W) := by
  sorry

theorem short_power {A : Type} [CommRing A] (p r b R : ℕ) (x y : A)
    (hp : p.Prime) (hr : 2 ≤ R) (hb : 0 < b) (he : p^r = b*R)
    (hy : (p:A) ∣ y^R) :
    (p:A)^(b+1) ∣ ((p:A)*x + y)^(p^r) - y^(p^r) := by
  sorry

theorem restricted {A : Type} [CommRing A] (p l : ℕ) (D : ℕ → A) (H : ℕ → ℕ)
    (hp : p.Prime) (hs : Short p l D H) (hd : (p:A) ∣ D l^p) (i : ℕ) (hi : i ≤ l) :
    (p:A) ∣ D i ^ (p^(l+1-i)) := by
  sorry

theorem full_turn {A : Type} [CommRing A] (p l : ℕ) (D : ℕ → A) (H : ℕ → ℕ)
    (hp : p.Prime) (hs : Short p l D H) (hd : (p:A) ∣ D l^p)
    (v : ℕ) (hv : Long p l D v) (i : ℕ) (hi : i ≤ l) :
    ∃ u : ℕ, (u:ZMod p) = multiplier p l H v ∧
      Step p (p^(l+2)) (p^(i+1)) (D i) (u:A) := by
  sorry

theorem lattice {A : Type} [CommRing A] (p l : ℕ) (D : ℕ → A) (H : ℕ → ℕ)
    (hp : p.Prime) (hs : Short p l D H) (hd : (p:A) ∣ D l^p)
    (v : ℕ) (hv : Long p l D v) (s : Finset ℕ) (hi : ∀ i ∈ s, i ≤ l)
    (n k : ℕ → ℕ) (hn : ∀ i ∈ s, 2 ≤ n i) :
    ∃ (a : ℕ) (W : A), (a:ZMod p) = multiplier p l H v ^ (∑ i ∈ s, k i) ∧
      orders D s (shifts p l n k) = (p:A)^(cost p s k) * ((a:A) * orders D s n + p * W) := by
  sorry

theorem normalized {A R : Type} [CommRing A] [CommRing R] {K : Type} [Field K]
    (p l : ℕ) [CharP K p] (D : ℕ → A) (H : ℕ → ℕ) (hp : p.Prime)
    (hs : Short p l D H) (hd : (p:A) ∣ D l^p) (v : ℕ) (hv : Long p l D v)
    (s : Finset ℕ) (hi : ∀ i ∈ s, i ≤ l) (n k : ℕ → ℕ) (hn : ∀ i ∈ s, 2 ≤ n i)
    (T : A →+ R) (ρ : R →+* K) :
    ∃ y : R, T (orders D s (shifts p l n k)) = (p:R)^(cost p s k) * y ∧
      ρ y = ρ (T (orders D s n)) *
        ZMod.castHom (dvd_refl p) K (multiplier p l H v) ^ (∑ i ∈ s, k i) := by
  sorry

theorem starting {A R : Type} [CommRing A] [CommRing R] {K : Type} [Field K]
    (p l : ℕ) (D : ℕ → A) (H : ℕ → ℕ) (T : ℕ → A →+ R) (ρ : R →+* K) (d : K)
    (hp : p.Prime) (hc : CartierData p l D H T ρ d) (i : ℕ) (hi : i ≤ l) :
    ρ (T i (∏ j ∈ Ico i (l+1), D j ^ (p-1))) =
      -d * ∏ j ∈ Ico i (l+1), (H j:K) := by
  sorry

theorem orbit {A R : Type} [CommRing A] [CommRing R] {K : Type} [Field K]
    (p l : ℕ) [CharP K p] (D : ℕ → A) (H : ℕ → ℕ) (hp : p.Prime)
    (hs : Short p l D H) (hd : (p:A) ∣ D l^p) (v : ℕ) (hv : Long p l D v)
    (T : ℕ → A →+ R) (ρ : R →+* K) (d : K) (hc : CartierData p l D H T ρ d)
    (hp3 : 3 ≤ p) (k : ℕ → ℕ) :
    ∃ y : R, T 0 (∏ i ∈ range (l+1), D i ^ (p-1 + k i * (p^(l+2)-1))) =
      (p:R)^(cost p (range (l+1)) k) * y ∧
      ρ y = -d * (∏ i ∈ range (l+1), (H i:K)) *
        ZMod.castHom (dvd_refl p) K (multiplier p l H v) ^ (∑ i ∈ range (l+1), k i) := by
  sorry

theorem exact_iff {A R : Type} [CommRing A] [CommRing R] [IsDomain R] {K : Type} [Field K]
    (p l : ℕ) [CharP K p] (D : ℕ → A) (H : ℕ → ℕ) (hp : p.Prime)
    (hs : Short p l D H) (hd : (p:A) ∣ D l^p) (v : ℕ) (hv : Long p l D v)
    (T : ℕ → A →+ R) (ρ : R →+* K) (d : K) (hc : CartierData p l D H T ρ d)
    (hp3 : 3 ≤ p) (k : ℕ → ℕ) (hr : (p:R) ≠ 0) (hk : ∀ a, ρ a = 0 ↔ (p:R) ∣ a)
    (hh : ∀ i ≤ l, (H i:K) ≠ 0) (hu : (v:K) ≠ 0) :
    Exact p (cost p (range (l+1)) k)
      (T 0 (∏ i ∈ range (l+1), D i ^ (p-1 + k i * (p^(l+2)-1)))) ↔ d ≠ 0 := by
  sorry

theorem family {A R : Type} [CommRing A] [CommRing R] [IsDomain R] {K : Type} [Field K]
    (p l : ℕ) [CharP K p] (D : ℕ → A) (hp : p.Prime) (hl : 1 ≤ l)
    (hn : 2^(l+2)-1 < p) (he : p ≡ 2 [MOD 2^(l+2)-1])
    (hs : Short p l D (doublingWeights p l)) (hd : (p:A) ∣ D l^p) (v : ℕ) (hv : Long p l D v)
    (T : ℕ → A →+ R) (ρ : R →+* K) (hc : CartierData p l D (doublingWeights p l) T ρ 1)
    (k : ℕ → ℕ) (hr : (p:R) ≠ 0) (hk : ∀ a, ρ a = 0 ↔ (p:R) ∣ a) (hu : (v:K) ≠ 0) :
    Exact p (cost p (range (l+1)) k)
      (T 0 (∏ i ∈ range (l+1), D i ^ (p-1 + k i * (p^(l+2)-1)))) := by
  sorry

theorem row {A R : Type} [CommRing A] [CommRing R] {K : Type} [Field K]
    (p : ℕ) [CharP K p] (D : ℕ → A) (H : ℕ → ℕ) (hs : Short p 1 D H)
    (j : ℕ) (hj : j < p) (T : A →+ R) (ρ : R →+* K) :
    ρ (T (D 0 ^ (p*j) * D 1 ^ (p-1-j))) =
      (H 0 : K)^j * ρ (T (D 1 ^ (p-1))) := by
  sorry

theorem genus_three {A R : Type} [CommRing A] [CommRing R] {K : Type} [Field K]
    (p : ℕ) [CharP K p] (D : ℕ → A) (H : ℕ → ℕ) (hp : p.Prime)
    (hs : Short p 1 D H) (hd : (p:A) ∣ D 1^p) (v : ℕ) (hv : Long p 1 D v)
    (T : A →+ R) (ρ : R →+* K) (B : K) (hB : ρ (T (D 1 ^ (p-1))) = -B)
    (j k m : ℕ) (hj : 1 ≤ j) (hj' : j+3 ≤ p) :
    ∃ y : R, T (D 0 ^ (p*j + k*(p^3-1)) * D 1 ^ (p-1-j + m*(p^3-1))) =
      (p:R)^(k*p + m*p^2) * y ∧ ρ y = -(H 0 : K)^j * B * ((v:K)*H 0)^(k+m) := by
  sorry

theorem eleven {A R : Type} [CommRing A] [CommRing R] [IsDomain R]
    (D : ℕ → A) (hs : Short 11 1 D (fun _ => 10)) (hd : (11:A) ∣ D 1^11)
    (hv : Long 11 1 D 7) (T : A →+ R) (ρ : R →+* ZMod 11)
    (hB : ρ (T (D 1 ^ 10)) = -5) (hr : (11:R) ≠ 0)
    (hk : ∀ a, ρ a = 0 ↔ (11:R) ∣ a) (k m : ℕ) :
    let x := T (D 0 ^ (11 + k*1330) * D 1 ^ (9 + m*1330))
    Exact 11 (k*11 + m*121) x ∧
      ∃ y : R, x = (11:R)^(k*11 + m*121) * y ∧ ρ y = 5 * 4^(k+m) := by
  sorry

namespace Jet

variable {R K : Type*} [CommRing R] [Field K] {p : ℕ}

structure Reduction (R K : Type*) [CommRing R] [Field K] (p : ℕ) where
  map : R →+* K
  onto : Function.Surjective map
  kernel : ∀ a, map a = 0 ↔ (p:R) ∣ a

end Jet

open Jet

section
variable {ι R : Type*} [Fintype ι] [CommRing R]

def traceForm (x z : ι → R) (j : ℕ) (X : ι → R) : R :=
  ∑ t, z t * x t^(j-1) * X t

end

section
variable {R : Type*} [CommRing R] {K ι : Type*} [Fintype ι]

def Jet.dualAt (N a : ℕ) (x z : ι → R) (D : Derivation ℤ R R) : Prop :=
  ∀ i : ℕ, 1 ≤ i → 2*i < N → traceForm x z i (D ∘ x) = if i=a then 1 else 0

end

def weight₂ (p i : ℕ) : ZMod p :=
  let m := (p^2-1)/2
  (-1:ZMod p)^(m-i) * ↑(m.choose i / p)

def returnUnit (p N j a : ℕ) : ZMod p := -weight₂ p ((p^2*a-j)/N)

def weights (p N : ℕ) (s : ℕ → ℕ) (i : ℕ) := (coeff p N (s (i+1)) (s i)).val

def back (p N l : ℕ) (s : ℕ → ℕ) := (returnUnit p N (s 0) (s l)).val

def orbitUnit (p N l : ℕ) (s : ℕ → ℕ) := multiplier p l (weights p N s) (back p N l s)

def startUnit (p N l : ℕ) (s : ℕ → ℕ) := ∏ i ∈ range (l+1), weights p N s i

def rowScale (p N : ℕ) (s : ℕ → ℕ) (j : ℕ) := weights p N s 0 ^ j * weights p N s 1

def rowStep (p N : ℕ) (s : ℕ → ℕ) := back p N 1 s * weights p N s 0

def seven (a b i : ℕ) := if i=0 then a else if i=1 then b else 4

def powers (i : ℕ) := 2^i

structure Shape (p N l : ℕ) (s : ℕ → ℕ) : Prop where
  prime : p.Prime
  odd : Odd p
  large : N < p
  positive : ∀ i ≤ l+1, 1 ≤ s i
  hol : ∀ i ≤ l, 2*s i < N
  pole : N < 2*s (l+1)
  bound : s (l+1) < N
  next : ∀ i ≤ l, s (i+1) ≡ p * s i [MOD N]
  close : s 0 ≡ p * s (l+1) [MOD N]

section
variable {ι K : Type*} [Fintype ι] [Field K]

def dual (N a : ℕ) (x z : ι → K) (D : Derivation ℤ K K) : Prop :=
  ∀ r : ℕ, 1 ≤ r → 2*r < N → traceForm x z r (D ∘ x) = if r = a then 1 else 0

end

section
variable {g : ℕ} {K : Type*} [Field K]

structure Chart (N : ℕ) (x z : Fin g → K) : Prop where
  size : N = 2*g+1
  points : Function.Injective x
  curve : ∀ t, z t^2 * (x t^N-1) = 1
  coordinates : ∀ E : Derivation ℤ K K, (∀ t, E (x t) = 0) → E = 0

end

section
variable {K : Type*} [Field K] {g : ℕ}

def singleForm (x z : Fin g → K) (r : ℕ) (E : Derivation ℤ K K) :=
  traceForm x z r (E ∘ x)

def contraction (N : ℕ) (x z : Fin g → K) (d : ℕ → K) (v : K)
    (E : Derivation ℤ K K) : K :=
  (∑ j ∈ Ico 1 N, d j * traceForm x z j (E ∘ x)) + E v

structure Tower (p N l : ℕ) (x z : Fin g → K) (s : ℕ → ℕ)
    (E : ℕ → Derivation ℤ K K) : Prop extends Chart N x z where
  prime : p.Prime
  odd : Odd p
  large : N < p
  positive : ∀ i ≤ l+1, 1 ≤ s i
  hol : ∀ i ≤ l, 2 * s i < N
  pole : N < 2 * s (l+1)
  bound : s (l+1) < N
  next : ∀ i ≤ l, s (i+1) ≡ p * s i [MOD N]
  basis : ∀ i ≤ l, dual N (s i) x z (E i)

def hwt (K : Type*) [Field K] (p N : ℕ) [CharP K p] (s : ℕ → ℕ) (i : ℕ) :=
  ZMod.castHom (dvd_refl p) K (coeff p N (s (i+1)) (s i))

def represents (D : Derivation ℤ K K) (n : ℕ) (F u : K) (a : Fin n → K) : Prop :=
  (∀ i, D (a i) = 0) ∧ u = ∑ i : Fin n, a i * D^[i.val] F

theorem Tower.basis_criterion {p N g l : ℕ} [CharP K p] {x z : Fin g → K}
    {s : ℕ → ℕ} {E : ℕ → Derivation ℤ K K} (t : Tower p N l x z s E)
    (d : ℕ → K) (hd : ∀ i ≤ l, ∀ j, E i (d j) = 0) (v : K) :
    let F := contraction N x z d v (E 0)
    ((E 0)^[p^(l+1)-1] F = 0 ↔ d (s (l+1)) = 0) ∧
      (d (s (l+1)) ≠ 0 → ∀ u : K, ∃! a, represents (E 0) (p^(l+1)) F u a) := by
  sorry

end

section

variable {K : Type*} [Field K] {p N g a b r : ℕ} [CharP K p]
    {x z : Fin g → K}

theorem Chart.rows (c : Chart N x z) (hp : p.Prime) (ho : Odd p) (hn : N < p)
    (P Q : Derivation ℤ K K) (hP : dual N a x z P) (hQ : dual N b x z Q)
    (ha : 1 ≤ a) (ha' : 2*a < N) (hb : 1 ≤ b) (hb' : 2*b < N) (e : b ≡ p*a [MOD N])
    (hr : N < 2*r) (hr' : r < N) (e' : r ≡ p*b [MOD N])
    (j : ℕ) (hj : j < p) :
    let H := ZMod.castHom (dvd_refl p) K (coeff p N b a)
    let B := ZMod.castHom (dvd_refl p) K (coeff p N r b)
    let f := singleForm x z r Q
    let g' := singleForm x z r P
    P^[p*j] (Q^[p-1-j] f) = -(H^j * B) ∧
      P^[p*j+p-1] (Q^[p-1-j] g') = -(H^(j+1) * B) := by
  sorry

end

section
variable {R : Type} [CommRing R] {g : ℕ}

def integralForm (N : ℕ) (x z : Fin g → R) (d : ℕ → R) (v : R)
    (D : Derivation ℤ R R) : R :=
  (∑ j ∈ Ico 1 N, d j * traceForm x z j (D ∘ x)) + D v

def invertibleAt (U : Subring R) (u : R) := ∃ w ∈ U, u*w=1

def polynomials (B : Subring R) (x y : Fin g → R) : Subring R :=
  Subring.closure ((B : Set R) ∪ Set.range x ∪ Set.range y)

structure Germ (p N : ℕ) (x y : Fin g → R) (O : Type) [CommRing O] where
  B : Subring R
  U : Subring R
  val : U →+* O
  relation : ∀ i, y i ^ 2 = x i ^ N - 1
  base : B ≤ U
  abscissas : ∀ i, x i ∈ U
  ordinates : ∀ i, y i ∈ U
  distinct : ∀ i j, i ≠ j → invertibleAt U (x i-x j)
  odd : invertibleAt U 2
  regular : ∀ u ∈ U, ∃ a ∈ polynomials B x y, invertibleAt U a ∧
    a*u ∈ polynomials B x y
  special : Prime (p : U)
  generic : ∀ a : R, ∃ b : U, ¬ (p:U) ∣ b ∧ (b:R)*a ∈ U

def sequence (D : ℕ → Derivation ℤ R R) (n : ℕ → ℕ) : ℕ → R → R
  | 0, u => u
  | j+1, u => sequence D n j ((D j)^[n j] u)

def primitive (p j : ℕ) (x z : Fin g → R) (P Q : Derivation ℤ R R) :=
  if j=0 then Q^[p-1] (traceForm x z 4 (Q ∘ x))
  else P^[p*j-1] (Q^[p-j] (traceForm x z 4 (P ∘ x)))

end

section
namespace Germ
variable {R : Type} [CommRing R] {p N g : ℕ} {x : Fin g → R} {O : Type} [CommRing O] {y : Fin g → R} (t : Germ p N x y O)
open Classical in

def specialize (u : R) : O := if h : u ∈ t.U then t.val ⟨u,h⟩ else 0

end Germ

end

section

variable {p N j r a i : ℕ}

theorem return_unit (hp : p.Prime) (ho : Odd p) (h : N < p) (hj : 0 < j) (hj' : 2*j < N)
    (hr : N < 2*r) (hr' : r < N) (he : j ≡ p*r [MOD N])
    (ha : 1 ≤ a) (ha' : 2*a < N) (hae : r ≡ p*a [MOD N]) :
    returnUnit p N j a ≠ 0 := by
  sorry

theorem long_eleven : returnUnit 11 7 2 1 = 7 := by
  sorry

end

section
variable {p N l : ℕ} {s : ℕ → ℕ}

theorem doubling_shape (hp : p.Prime) (hl : 1 ≤ l)
    (hn : 2^(l+2)-1 < p) (he : p ≡ 2 [MOD 2^(l+2)-1]) :
    Shape p (2^(l+2)-1) l powers := by
  sorry

theorem seven_shape {a b : ℕ} (hp : p.Prime) (h : 7 < p)
    (he : (p ≡ 2 [MOD 7] ∧ a=1 ∧ b=2) ∨ (p ≡ 4 [MOD 7] ∧ a=2 ∧ b=1)) :
    Shape p 7 1 (seven a b) := by
  sorry

theorem Shape.row_units (h : Shape p N 1 s) (j : ℕ) (L : Type) [Field L] [CharP L p] :
    (rowScale p N s j : L) ≠ 0 ∧ (rowStep p N s : L) ≠ 0 := by
  sorry

theorem eleven_constants :
    rowScale 11 7 (seven 2 1) 1 = 50 ∧ rowStep 11 7 (seven 2 1) = 70 := by
  sorry

end

section

variable {R K : Type} [CommRing R] [Field K] {p N l g : ℕ}
    {x z : Fin g → R} {s : ℕ → ℕ}
variable {O : Type} [CommRing O] {y : Fin g → R}
variable {L : Type} [Field L] [CharP L p] [CharP K p] [IsDomain R] [CharZero R]
    [IsDomain O] [CharZero O]

theorem Germ.orbit_formula (t : Germ p N x y O) (h : Shape p N l s)
    (r : Reduction R K p) (q : Reduction O L p)
    (hs : N = 2*g+1) (hu : ∀ a : ℕ, ¬p ∣ a → IsUnit (a:R))
    (hz : ∀ i, z i*y i = 1) (hfinite : (t.B.map r.map : Set K).Finite)
    (D : ℕ → Derivation ℤ R R) (hd : ∀ i ≤ l, dualAt N (s i) x z (D i))
    (hc : ∀ i ≤ l, ∀ u ∈ t.B, D i u = 0)
    (d : ℕ → R) (hd' : ∀ j, d j ∈ t.B) (v : R)
    (hr : integralForm N x z d v (D 0) ∈ t.U) (k : ℕ → ℕ) :
    let n := shifts p l (fun _ => p-1) k
    let b := cost p (range (l+1)) k
    let u := t.specialize (sequence D n (l+1) (integralForm N x z d v (D 0)))
    let w := ((orbitUnit p N l s).val:L)
    w ≠ 0 ∧ (startUnit p N l s:L) ≠ 0 ∧
    (Exact p b u ↔ ¬(p:O) ∣ t.specialize (d (s (l+1)))) ∧
    ∃ a : O, u = (p:O)^b*a ∧
      q.map a = -q.map (t.specialize (d (s (l+1)))) * (startUnit p N l s:L) *
        w^(∑ i ∈ range (l+1), k i) := by
  sorry

theorem Germ.doubling_formula (t : Germ p (2^(l+2)-1) x y O)
    (hp : p.Prime) (hl : 1 ≤ l) (hn : 2^(l+2)-1 < p) (he : p ≡ 2 [MOD 2^(l+2)-1])
    (r : Reduction R K p) (q : Reduction O L p)
    (hs : 2^(l+2)-1 = 2*g+1) (hu : ∀ a : ℕ, ¬p ∣ a → IsUnit (a:R))
    (hz : ∀ i, z i*y i = 1) (hfinite : (t.B.map r.map : Set K).Finite)
    (D : ℕ → Derivation ℤ R R) (hd : ∀ i ≤ l, dualAt (2^(l+2)-1) (2^i) x z (D i))
    (hc : ∀ i ≤ l, ∀ u ∈ t.B, D i u = 0)
    (k : ℕ → ℕ) :
    let N := 2^(l+2)-1
    let n := shifts p l (fun _ => p-1) k
    let b := cost p (range (l+1)) k
    let u := t.specialize (sequence D n (l+1) (∏ j, x j))
    Exact p b u ∧ ∃ a : O, u = (p:O)^b*a ∧ q.map a = -(startUnit p N l powers:L) *
       ((orbitUnit p N l powers).val:L)^(∑ i ∈ range (l+1), k i) := by
  sorry

end

section

variable {R K : Type} [CommRing R] [Field K] {p N l g : ℕ}
    {x z : Fin g → R} {s : ℕ → ℕ}
variable {O : Type} [CommRing O] {y : Fin g → R}
variable {L : Type} [Field L] [CharP L p] [CharP K p] [IsDomain R] [CharZero R]
    [IsDomain O] [CharZero O]
variable {a b : ℕ} {P Q : Derivation ℤ R R}

omit [IsDomain O] [CharZero O] in
theorem Germ.seven_row (t : Germ p 7 x y O) (hp : p.Prime) (h : 7 < p)
    (he : (p ≡ 2 [MOD 7] ∧ a=1 ∧ b=2) ∨ (p ≡ 4 [MOD 7] ∧ a=2 ∧ b=1))
    (r : Reduction R K p) (hs : 7 = 2*g+1)
    (hu : ∀ n : ℕ, ¬p ∣ n → IsUnit (n:R))
    (hz : ∀ i, z i*y i = 1) (hfinite : (t.B.map r.map : Set K).Finite)
    (hP : dualAt 7 a x z P) (hQ : dualAt 7 b x z Q)
    (hp₀ : ∀ u ∈ t.B, P u = 0) (hq₀ : ∀ u ∈ t.B, Q u = 0)
    (q : Reduction O L p) (j : ℕ) (hj : j ≤ p) :
    let v := t.specialize (primitive p j x z P Q)
    q.map v = -(rowScale p 7 (seven a b) j : L) ∧ ¬(p:O) ∣ v ∧
      multiplicity p ((p*j).factorial * (p-j).factorial) =
        if j = 0 then 1 else if j = p then p+1 else j := by
  sorry

omit [IsDomain O] [CharZero O] [CharP L p] in
theorem Germ.seven_lattice (t : Germ p 7 x y O) (hp : p.Prime) (h : 7 < p)
    (he : (p ≡ 2 [MOD 7] ∧ a=1 ∧ b=2) ∨ (p ≡ 4 [MOD 7] ∧ a=2 ∧ b=1))
    (r : Reduction R K p) (hs : 7 = 2*g+1)
    (hu : ∀ n : ℕ, ¬p ∣ n → IsUnit (n:R))
    (hz : ∀ i, z i*y i = 1) (hfinite : (t.B.map r.map : Set K).Finite)
    (hP : dualAt 7 a x z P) (hQ : dualAt 7 b x z Q)
    (hp₀ : ∀ u ∈ t.B, P u = 0) (hq₀ : ∀ u ∈ t.B, Q u = 0)
    (q : Reduction O L p) (j k u : ℕ) (hj : 1 ≤ j) (hj' : j+2 ≤ p) :
    let n := p*j+k*(p^3-1)
    let m := p-j+u*(p^3-1)
    let b' := k*p+u*p^2
    let c := -(rowScale p 7 (seven a b) j:L)*(rowStep p 7 (seven a b):L)^(k+u)
    (∃ v : O, t.specialize (P^[n-1] (Q^[m] (traceForm x z 4 (P ∘ x)))) =
      (p:O)^b'*v ∧ q.map v = c) ∧
    (j+3 ≤ p → ∃ v : O, t.specialize (P^[n] (Q^[m-1] (traceForm x z 4 (Q ∘ x)))) =
      (p:O)^b'*v ∧ q.map v = c) := by
  sorry

end

section

variable {R K : Type} [CommRing R] [Field K] {p N l g : ℕ}
    {x z : Fin g → R} {s : ℕ → ℕ}
variable {O : Type} [CommRing O] {y : Fin g → R}
variable {L : Type} [Field L] [CharP L 11] [CharP K 11] [IsDomain R] [CharZero R]
    [IsDomain O] [CharZero O]

theorem Germ.eleven_product (t : Germ 11 7 x y O)
    (r : Reduction R K 11) (q : Reduction O L 11) (hs : 7 = 2*g+1)
    (hu : ∀ n : ℕ, ¬11 ∣ n → IsUnit (n:R))
    (hz : ∀ i, z i*y i = 1) (hfinite : (t.B.map r.map : Set K).Finite)
    (P Q : Derivation ℤ R R) (hP : dualAt 7 2 x z P) (hQ : dualAt 7 1 x z Q)
    (hp₀ : ∀ u ∈ t.B, P u = 0) (hq₀ : ∀ u ∈ t.B, Q u = 0) (k u : ℕ) :
    let A := t.specialize (P^[11+k*1330] (Q^[9+u*1330] (∏ j, x j)))
    Exact 11 (k*11+u*121) A ∧
      ∃ w : O, A = (11:O)^(k*11+u*121)*w ∧ q.map w = 5*4^(k+u) := by
  sorry

omit [IsDomain R] [CharZero R] in
theorem independent_directions (l N : ℕ) (d : ℕ → ℕ)
    (D : ℕ → Derivation ℤ R R) (hd : ∀ i ≤ l, dualAt N (d i) x z (D i))
    (hi : ∀ i ≤ l, 1 ≤ d i ∧ 2*d i < N)
    (hinj : Set.InjOn d (Set.Iic l)) (u : ℕ → R)
    (he : ∑ i ∈ range (l+1), u i • D i = 0) : ∀ i ≤ l, u i = 0 := by
  sorry

end

section

variable {K : Type*} [Field K] {ζ : K}

def periodSum (ζ : K) := ζ+ζ^2+ζ^4

theorem branch_divisor (h : IsPrimitiveRoot ζ 7) :
    let s := periodSum ζ
    ζ ≠ ζ^2 ∧ ζ ≠ ζ^4 ∧ ζ^2 ≠ ζ^4 ∧
    ζ^7 = 1 ∧ (ζ^2)^7 = 1 ∧ (ζ^4)^7 = 1 ∧
    s^2+s+2 = 0 ∧ (2*s+1)^2 = -7 ∧ periodSum (ζ^3) = -1-s ∧
    ∀ X : K, (X-ζ)*(X-ζ^2)*(X-ζ^4) = X^3-s*X^2+(-1-s)*X-1 := by
  sorry

theorem branch_reduction {p : ℕ} [CharP K p] (hp : p.Prime) (hn : 7 < p)
    (he : p ≡ 2 [MOD 7] ∨ p ≡ 4 [MOD 7]) (h : IsPrimitiveRoot ζ 7) :
    periodSum ζ ∈ (⊥ : Subfield K) ∧ 2*periodSum ζ+1 ≠ 0 := by
  sorry

end

theorem eleven_coeff : coeff 11 7 1 2 = 10 ∧ coeff 11 7 4 1 = 5 ∧
    -(coeff 11 7 1 2) * coeff 11 7 4 1 = 5 ∧
    coeff 11 7 1 2 * 7 = 4 := by
  sorry

theorem seventeen_coeff :
    -(coeff 17 15 2 1 * coeff 17 15 4 2 * coeff 17 15 8 4) = 6 := by
  sorry

theorem doubling_primes (l b : ℕ) :
    ∃ p > max b (2^(l+2)-1), p.Prime ∧ p ≡ 2 [MOD 2^(l+2)-1] := by
  sorry

end MixedDerivatives
