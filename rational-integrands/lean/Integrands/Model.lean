module

public import Integrands.Definitions

@[expose] public section
noncomputable section
namespace Integrands
open Set Submodule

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

end Integrands
