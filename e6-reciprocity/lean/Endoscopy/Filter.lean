module

public import Endoscopy.Projection
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Finset.Sigma

@[expose] public section
noncomputable section
namespace Endoscopy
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

theorem separate {I : Type} [Fintype I] (v : I → D.Line) :
    ∃ F, D.isolates F v := by
  classical
  have test (i : I) : ∃ p : D.Site, v i p = D.prescribed p → v i = D.prescribed := by
    by_cases h : v i = D.prescribed
    · exact ⟨⟨0,Or.inl rfl⟩,fun _ => h⟩
    obtain ⟨p,hp⟩ := Function.ne_iff.mp h
    exact ⟨p,fun eq => absurd eq hp⟩
  choose p hp using test
  exact ⟨univ.image p,fun i => ⟨fun hx => hp i (hx _ (mem_image_of_mem p (mem_univ i))),
    fun e x _ => congrFun e x⟩⟩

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

theorem Lists.filter (V : D.Lists) : ∃ F, V.good F := by
  obtain ⟨F,hF⟩ := D.separate (Sum.elim V.g.image (Sum.elim V.h.image
    (Sum.elim V.j.image V.p.image)))
  exact ⟨F,fun i => hF (.inl i),fun i => hF (.inr (.inl i)),
    fun i => hF (.inr (.inr (.inl i))),fun i => hF (.inr (.inr (.inr i)))⟩

/- The arithmetic multiplicity times the compact-character trace. -/
open Classical in
def Listing.count (V : D.Listing) (typeAt : V.I → ℕ) (i : V.I) : ℕ :=
  if V.image i = D.prescribed then V.mult i * typeAt i else 0

open Classical in
def Listing.trace (V : D.Listing) (F : Finset D.Site) (typeAt : V.I → ℕ)
    (localTest : V.I → Test) (t : Lattice) : ℂ :=
  ∑ i, if D.accept F (V.image i) then (V.mult i : ℂ) * typeAt i * localTest i t else 0

theorem Listing.filtered (V : D.Listing) {F : Finset D.Site} (h : D.isolates F V.image)
    (typeAt : V.I → ℕ) (f : V.I → Test) (t : Lattice) :
    V.trace F typeAt f t = ∑ i, (V.count typeAt i : ℂ) * f i t := by
  classical
  apply sum_congr rfl
  intro i _
  simp only [h i,count]
  split <;> simp

theorem Listing.extract (V : D.Listing) {F : Finset D.Site} (h : D.isolates F V.image)
    (typeAt : V.I → ℕ) (f : V.I → Test) {c : V.I → ℂ} (hc : ∀ i, Has (f i) (c i)) :
    Has (V.trace F typeAt f) (∑ i, (V.count typeAt i : ℂ) * c i) := by
  rw [show V.trace F typeAt f = _ from funext (V.filtered h typeAt f)]
  exact Has.total univ (fun i t => (V.count typeAt i : ℂ) * f i t)
    (fun i => (V.count typeAt i : ℂ) * c i) fun i _ => (hc i).scale _

theorem Listing.present (V : D.Listing) (a : V.I → ℕ) {i : V.I} (h : V.count a i ≠ 0) :
    V.image i = D.prescribed ∧ a i ≠ 0 := by
  classical
  unfold count at h
  split at h
  · exact ⟨by assumption, right_ne_zero_of_mul h⟩
  · contradiction

end Level
end Endoscopy
