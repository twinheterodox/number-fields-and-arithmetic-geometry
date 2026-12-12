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

end MixedDerivatives
