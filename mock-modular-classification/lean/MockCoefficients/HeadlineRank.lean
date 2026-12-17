module

public import MockCoefficients.HeadlineInputs

@[expose] public section
noncomputable section
namespace MockCoefficients
namespace Headline
open OAI.NumberTheory.Transcendence.MixedTate.Modular
open OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight
open Arcs Jet Coordinates Arithmetic Eigenforms Period
open Finset Filter UpperHalfPlane CongruenceSubgroup IntermediateField
open scoped Classical ComplexConjugate ModularForm Modular MatrixGroups
variable {r M N w d : ℕ} {F G : ℂ → ℂ}

/-- The basis is indexed by the full set of primitive forms and their
allowed shifts. The normalization uses the original principal level. -/
def decomposition (M r : ℕ) (G : ℂ → ℂ) (g : CuspSpace (M^2) r)
    (B : Module.Basis (Copy r (M^2)) ℂ (CuspSpace (M^2) r)) : Prop :=
  restrictH (newShadow M r G) = (g : ℍ → ℂ) ∧
    ∀ i, ∀ z : ℍ, (B i) z = i.f (ofComplex (i.d * (z : ℂ)))

/-- Representatives of the distinct occupied non-CM twist classes. -/
def represents {J : Type} (g : CuspSpace N r)
    (B : Module.Basis (Copy r N) ℂ (CuspSpace N r)) (u : J → Weight.Newform r) : Prop :=
  (∀ i, ¬ CM (u i)) ∧
  (∀ i j, Twisted (u i) (u j) → i = j) ∧
  (∀ j, ∃ i : Copy r N, Twisted i.f (u j) ∧ B.repr g i ≠ 0) ∧
  (∀ i, B.repr g i ≠ 0 → ¬ CM i.f → ∃ j, Twisted i.f (u j))

theorem classify (P : ∀ s : Weight.Newform r, PlaneInput s) (hd : degreeInput P)
    (hs : ∀ s : Weight.Newform r, SelfCM s → CM s)
    (h : Maass M r F G) (c : CuspData w d F G) (hw : w ∣ M) :
    ∃ (g : CuspSpace (M^2) r) (B : Module.Basis (Copy r (M^2)) ℂ (CuspSpace (M^2) r)),
      decomposition M r G g B ∧
      ((∀ n : ℕ, 0 < n → positivePart w d r F G n ∈ algs) ↔
        Polar algs (-(r:ℤ)) (restrictH F) ∧ ∀ i, B.repr g i ≠ 0 → CM i.f) := by
  let : NeZero M := ⟨h.level.ne'⟩
  obtain ⟨_,g,_,hg,_,ha,_⟩ := period_rank (planes P) hs (show algs ≤ piField from le_sup_left)
    (independence P hd) h c hw
  refine ⟨g,eigenBasis _ _,⟨hg,fun i z => congrFun (copy_dilate i).symm z⟩,?_⟩
  refine Iff.trans ?_ ha
  constructor
  · exact fun H n => H (n+1) (Nat.succ_pos n)
  · intro H n hn
    simpa only [Arithmetic.sequence,Nat.sub_add_cancel hn] using H (n-1)

theorem coefficient_rank (P : ∀ s : Weight.Newform r, PlaneInput s) (hd : degreeInput P)
    (hs : ∀ s : Weight.Newform r, SelfCM s → CM s)
    (h : Maass M r F G) (c : CuspData w d F G) (hw : w ∣ M)
    (hp : Polar algs (-(r:ℤ)) (restrictH F)) :
    let a := Arithmetic.sequence w d r F G
    ∃ (g : CuspSpace (M^2) r) (B : Module.Basis (Copy r (M^2)) ℂ (CuspSpace (M^2) r))
      (J : Type) (_ : Fintype J) (u : J → Weight.Newform r),
      decomposition M r G g B ∧ represents g B u ∧
      Algebra.trdeg algs (adjoin algs (Set.range a)) = (Fintype.card J : Cardinal) ∧
      Algebra.trdeg piField (adjoin piField (Set.range a)) = (Fintype.card J : Cardinal) := by
  intro a
  let : NeZero M := ⟨h.level.ne'⟩
  obtain ⟨_,g,_,hg,hr,_⟩ := period_rank (planes P) hs (show algs ≤ piField from le_sup_left)
    (independence P hd) h c hw
  obtain ⟨ft,_,_,_,_,_,_,_,he⟩ := hr
  obtain ⟨h₁,h₂,_⟩ := he ((polar_eq_algs h).mpr hp)
  refine ⟨g,eigenBasis _ _,ActiveClass g,ft,fun j => representative j.val,
    ⟨hg,fun i z => congrFun (copy_dilate i).symm z⟩,?_,h₁,h₂⟩
  refine ⟨fun j => representative_noncm j.val,
    fun _ _ htw => Subtype.ext (representatives_apart htw),
    fun j => (active_class_iff g j.val).mp j.property,?_⟩
  intro i hi hcm
  let j : TwistClass r (M^2) := Quotient.mk _ ⟨i,hcm⟩
  have ht : Twisted i.f (representative j) :=
    (tag_some i j).mp (by simp [Eigenforms.tag,hcm,j])
  exact ⟨⟨j,(active_class_iff g j).mpr ⟨i,ht,hi⟩⟩,ht⟩

end Headline
end MockCoefficients
