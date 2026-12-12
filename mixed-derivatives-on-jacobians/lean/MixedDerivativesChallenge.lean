module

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

end MixedDerivatives
