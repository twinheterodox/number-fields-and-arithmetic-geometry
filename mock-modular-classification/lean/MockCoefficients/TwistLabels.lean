module

public import MockCoefficients.TwistClasses

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Eigenforms
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight
open Finset Filter UpperHalfPlane
open scoped Classical ComplexConjugate ModularForm Modular
variable {r M N : ℕ}

open Arithmetic Jet
variable {s t u : Weight.Newform r}

abbrev OrdinaryCopy (r N : ℕ) := {i : Copy r N // ¬ CM i.f}

def twistSetoid (r N : ℕ) : Setoid (OrdinaryCopy r N) where
  r i j := Twisted i.val.f j.val.f
  iseqv := ⟨fun i => Twisted.refl i.val.f,fun h => Twisted.symm h,
    fun h h' => Twisted.trans h h'⟩

abbrev TwistClass (r N : ℕ) := Quotient (twistSetoid r N)

def tag (i : Copy r N) : Option (TwistClass r N) :=
  if hi : CM i.f then none else some (Quotient.mk _ ⟨i,hi⟩)

def representative (j : TwistClass r N) : Weight.Newform r := j.out.val.f

theorem representative_noncm (j : TwistClass r N) : ¬CM (representative j) :=
  j.out.property

theorem representatives_apart {j k : TwistClass r N}
    (h : Twisted (representative j) (representative k)) : j = k := by
  have he : Quotient.mk (twistSetoid r N) j.out = Quotient.mk _ k.out := Quotient.sound h
  rwa [j.out_eq,k.out_eq] at he

theorem tag_none (i : Copy r N) : tag i = none ↔ CM i.f := by
  simp [tag]

theorem quotient_rep {α : Type} (R : Setoid α) (i : α) (j : Quotient R) :
    Quotient.mk R i = j ↔ R.r i j.out := by
  constructor
  · exact fun he => Quotient.exact (he.trans j.out_eq.symm)
  · exact fun h => (Quotient.sound h).trans j.out_eq

theorem tag_some (i : Copy r N) (j : TwistClass r N) :
    tag i = some j ↔ Twisted i.f (representative j) := by
  by_cases hi : CM i.f
  · rw [(tag_none i).mpr hi]
    exact iff_of_false (by simp) fun h => representative_noncm j (h.cm hi)
  rw [tag,dite_eq_right hi,Option.some.injEq]
  exact quotient_rep (twistSetoid r N) ⟨i,hi⟩ j

theorem tag_eq (i j : Copy r N) (h : Twisted i.f j.f) : tag i = tag j := by
  cases ht : tag j with
  | none => exact (tag_none i).mpr (h.cm_iff.mpr ((tag_none j).mp ht))
  | some k => exact (tag_some i k).mpr (h.trans ((tag_some j k).mp ht))

theorem tag_bar (i : Copy r N) : tag i.bar = tag i := (tag_eq i i.bar (twist_bar i.f)).symm

theorem tag_iff (i j : Copy r N) (hi : ¬CM i.f) :
    tag i = tag j ↔ Twisted i.f j.f := by
  refine ⟨fun he => ?_,tag_eq i j⟩
  cases ht : tag j with
  | none => exact (hi ((tag_none i).mp (he.trans ht))).elim
  | some k => exact ((tag_some i k).mp (he.trans ht)).trans ((tag_some j k).mp ht).symm

end Eigenforms
end MockCoefficients
