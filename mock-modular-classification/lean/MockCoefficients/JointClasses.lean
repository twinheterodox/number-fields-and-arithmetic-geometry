module

public import MockCoefficients.CommonNormalization

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Eigenforms
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight
open Finset Filter UpperHalfPlane
open scoped Classical ComplexConjugate ModularForm Modular
variable {r M N : ℕ}

open Arithmetic Jet Arcs Coordinates IntermediateField
variable {I : Type} {k : I → ℕ} [NeZero N] {K : IntermediateField ℚ ℂ}
variable (P : ∀ r, ∀ s : Weight.Newform r, PrimitivePlane s)

abbrev MultiClass (N : ℕ) := Σ r, TwistClass r N

def jointRatio (j : MultiClass N) := ratio (P j.1) j.2

/-- Independence for finite selections of distinct non-CM classes, with
separate indices for different weights. -/
def jointIndependent (P : ∀ r, ∀ s : Weight.Newform r, PrimitivePlane s)
    (K : IntermediateField ℚ ℂ) (N : ℕ) :=
  ∀ {J : Type} [Finite J] (u : J → MultiClass N), Function.Injective u →
    AlgebraicIndependent K (jointRatio P ∘ u)

variable {P}

theorem jointIndependent.weight (h : jointIndependent P K N) (r : ℕ) :
    AlgebraicIndependent K (ratio (P r) (N := N)) := by
  exact h (fun j : TwistClass r N => ⟨r,j⟩) fun _ _ he => by simpa using he

variable (g : ∀ i, CuspSpace N (k i))

def familyIndex (u : Σ i, ActiveClass (g i)) : MultiClass N :=
  ⟨k u.1,u.2.val⟩

abbrev occupied := Set.range (familyIndex g)

def inUnion (i : I) (j : ActiveClass (g i)) : occupied g :=
  ⟨familyIndex g ⟨i,j⟩,Set.mem_range_self _⟩

theorem inUnion_surj (j : occupied g) : ∃ i u, inUnion g i u = j := by
  obtain ⟨j,⟨i,u⟩,rfl⟩ := j
  exact ⟨i,u,rfl⟩

theorem inUnion_same {i l : I} {u : ActiveClass (g i)} {v : ActiveClass (g l)}
    (h : inUnion g i u = inUnion g l v) : k i = k l :=
  congrArg (fun j : occupied g => j.val.1) h

theorem occupied_iff (j : MultiClass N) :
    j ∈ occupied g ↔ ∃ (i : I) (z : TwistClass (k i) N), (⟨k i,z⟩ : MultiClass N) = j ∧
      ∃ t, Twisted t.f (representative z) ∧ (eigenBasis N (k i)).repr (g i) t ≠ 0 := by
  constructor
  · rintro ⟨⟨i,u⟩,rfl⟩
    exact ⟨i,u.val,rfl,(active_class_iff _ _).mp u.property⟩
  · rintro ⟨i,z,rfl,hz⟩
    exact ⟨⟨i,⟨z,(active_class_iff _ _).mpr hz⟩⟩,rfl⟩

theorem union_degree [Finite I] {a : I → ℕ → ℂ} (hk : algs ≤ K)
    (hi : jointIndependent P K N)
    (he : ∀ i, generated algs (a i) = generated algs (activeRatio (P (k i)) (g i))) :
    Algebra.trdeg K (adjoin K (Set.range (fun x : I × ℕ => a x.1 x.2))) =
      (Nat.card (occupied g) : Cardinal) := by
  have : Finite (occupied g) := Set.finite_range _ |>.to_subtype
  let := Fintype.ofFinite (occupied g)
  rw [Nat.card_eq_fintype_card]
  exact family_rank (A := a) (t := fun j : occupied g => jointRatio P j.val)
    (inUnion g) (inUnion_surj g) he hk
    (hi (fun j : occupied g => j.val) Subtype.val_injective)

end Eigenforms
end MockCoefficients
